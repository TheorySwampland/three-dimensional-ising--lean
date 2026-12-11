module

public import NonGaussianQFT.Fold.GlueAction

/-! Gluing finite graph actions along a fixed plane. Multiplication of
Boltzmann weights becomes convolution of their spin Fourier coefficients.
All matching parity sources off the plane vanish by support. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open FiniteSpin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] in
theorem spinCharacter_add (p q : Source V) (σ : V → Bool) :
    spinCharacter (p + q) σ = spinCharacter p σ * spinCharacter q σ := by
  have h (a b : ZMod 2) (s : Bool) :
      sign s ^ (a + b).val = sign s ^ a.val * sign s ^ b.val := by
    have h₂ : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h₂ a with rfl | rfl <;> rcases h₂ b with rfl | rfl <;>
      simp only [zero_add, add_zero, CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one] <;>
      cases s <;> norm_num [sign]
  unfold spinCharacter monomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ => h _ _ _

omit [DecidableEq V] in
private theorem spinCharacter_flip (flip : V ≃ V) (invol : ∀ x, flip (flip x) = x)
    (p : Source V) (σ : V → Bool) :
    spinCharacter (p ∘ flip) σ = spinCharacter p (σ ∘ flip) := by
  unfold spinCharacter monomial
  exact Fintype.prod_equiv flip _ _ fun x => by simp only [Function.comp_apply, invol]

private theorem sum_spinCharacter_mul (σ τ : V → Bool) :
    (∑ t : Source V, spinCharacter t σ * spinCharacter t τ) =
      if σ = τ then (2 : ℝ) ^ Fintype.card V else 0 := by
  have h (a b : Bool) : (∑ z : ZMod 2, sign a ^ z.val * sign b ^ z.val) =
      if a = b then (2 : ℝ) else 0 := by
    change (∑ z : Fin 2, sign a ^ z.val * sign b ^ z.val) = _
    rw [Fin.sum_univ_two]
    cases a <;> cases b <;> norm_num [sign]
  unfold spinCharacter monomial
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : V => ZMod 2)
    (fun x z => sign (σ x) ^ z.val * sign (τ x) ^ z.val)]
  simp only [h, Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ, funext_iff]

namespace Graph

/-- Invert the spin transform after inserting an arbitrary source `p`.
With `p = 0` this expands the Boltzmann weight itself. -/
theorem exp_action_mul_character_eq_sum (g : Graph V E) (D : Finset V)
    (p : Source V) (σ : V → Bool) :
    Real.exp (g.action D σ) * spinCharacter p σ =
      ∑ t : Source V, g.Z D (p + t) * spinCharacter t σ := by
  apply mul_left_cancel₀ (show (2 : ℝ) ^ Fintype.card V ≠ 0 by positivity)
  symm
  calc
    _ = ∑ t : Source V, ∑ τ, Real.exp (g.action D τ) *
        spinCharacter (p + t) τ * spinCharacter t σ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_mul, g.sum_exp_action_mul_character, mul_assoc]
    _ = ∑ τ, Real.exp (g.action D τ) * spinCharacter p τ *
        (∑ t : Source V, spinCharacter t τ * spinCharacter t σ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [spinCharacter_add]; ring
    _ = _ := by
      simp only [sum_spinCharacter_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, mul_comm ((2 : ℝ) ^ Fintype.card V)]

/-- Factorization of the action implies convolution of the two families
of source partition sums. Here no support restriction is imposed. -/
private theorem Z_eq_convolution (full half : Graph V E) (D A B : Finset V) (flip : V ≃ V)
    (invol : ∀ x, flip (flip x) = x)
    (h : ∀ σ, full.action D σ = half.action A σ + half.action B (σ ∘ flip))
    (p q : Source V) :
    full.Z D (p + q ∘ flip) =
      ∑ t : Source V, half.Z A (p + t ∘ flip) * half.Z B (q + t) := by
  apply mul_left_cancel₀ (show (2 : ℝ) ^ Fintype.card V ≠ 0 by positivity)
  calc
    _ = ∑ σ, ∑ t : Source V, Real.exp (half.action A σ) *
        spinCharacter (p + t ∘ flip) σ * half.Z B (q + t) := by
      rw [← full.sum_exp_action_mul_character]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [h, Real.exp_add, spinCharacter_add, spinCharacter_flip flip invol,
        mul_mul_mul_comm, half.exp_action_mul_character_eq_sum B, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [spinCharacter_add, spinCharacter_flip flip invol]
      ring
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_mul, half.sum_exp_action_mul_character, mul_assoc]

private theorem support_of_Z_ne_zero (g : Graph V E) {D : Finset V} {p : Source V}
    (h : g.Z D p ≠ 0) : SupportedIn p D := by
  by_contra hn
  apply h
  exact Finset.sum_eq_zero fun n _ => by
    by_contra hm
    exact hn (g.supportedIn_of_mass_ne_zero hm)

/-- A term surviving in the convolution has its matching source on the
plane. Off the plane at most one of the two half-domains is present. -/
private theorem plane_support (half : Graph V E) {side plane S T : Finset V} {flip : V ≃ V}
    (invol : ∀ x, flip (flip x) = x) (fixed : ∀ x ∈ plane, flip x = x)
    (opposite : ∀ x ∈ side, flip x ∉ side) (hS : S ⊆ side) (hT : T ⊆ side)
    {p q t : Source V} (hp : SupportedIn p S) (hq : SupportedIn q T)
    (hne : half.Z (S ∪ plane) (p + t ∘ flip) * half.Z (T ∪ plane) (q + t) ≠ 0) :
    SupportedIn t plane := by
  have ha := half.support_of_Z_ne_zero (left_ne_zero_of_mul hne)
  have hb := half.support_of_Z_ne_zero (right_ne_zero_of_mul hne)
  intro x hx
  by_cases hxt : x ∈ T
  · have hs : flip x ∉ S := fun h => opposite x (hT hxt) (hS h)
    have hf : flip x ∉ plane := by
      intro he
      exact hx (by rwa [← invol x, fixed (flip x) he])
    simpa only [Pi.add_apply, hp _ hs, zero_add, Function.comp_apply, invol] using
      ha (flip x) (by simp only [Finset.mem_union, hs, hf, or_self, not_false_eq_true])
  · simpa only [Pi.add_apply, hq _ hxt, zero_add] using
      hb x (by simp only [Finset.mem_union, hxt, hx, or_self, not_false_eq_true])

omit [Fintype V] [DecidableEq V] in
private theorem comp_flip_of_supported {plane : Finset V} {flip : V ≃ V}
    (fixed : ∀ x ∈ plane, flip x = x) {t : Source V} (ht : SupportedIn t plane) :
    t ∘ flip = t := by
  funext x
  by_cases hx : x ∈ plane
  · rw [Function.comp_apply, fixed x hx]
  · have hf : flip x ∉ plane := fun h => hx (flip.injective (fixed _ h) ▸ h)
    rw [Function.comp_apply, ht _ hf, ht _ hx]

/-- Glue two induced half-domains with a common fixed plane by matching
the parity source at every plane vertex. -/
theorem Z_eq_seam_of_action (full half : Graph V E) (side plane : Finset V) (flip : V ≃ V)
    (invol : ∀ x, flip (flip x) = x) (fixed : ∀ x ∈ plane, flip x = x)
    (opposite : ∀ x ∈ side, flip x ∉ side)
    (h : ∀ S ⊆ side, ∀ T ⊆ side, ∀ σ,
      full.action (S ∪ plane ∪ T.map flip.toEmbedding) σ =
        half.action (S ∪ plane) σ + half.action (T ∪ plane) (σ ∘ flip))
    (S : Finset V) (hS : S ⊆ side) (T : Finset V) (hT : T ⊆ side)
    (p q : Source V) (hp : SupportedIn p S) (hq : SupportedIn q T) :
    full.Z (S ∪ plane ∪ T.map flip.toEmbedding) (p + q ∘ flip) =
      half.seam plane (S ∪ plane) (T ∪ plane) p q := by
  rw [full.Z_eq_convolution half _ _ _ flip invol (h S hS T hT), seam]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
  · intro t ht
    by_contra hn
    exact (Finset.mem_sdiff.mp ht).2 (mem_planeIndices.mpr
      (half.plane_support invol fixed opposite hS hT hp hq hn))
  · intro t ht
    rw [comp_flip_of_supported fixed (mem_planeIndices.mp ht)]

end Graph

/-- Construct a folded graph from the pointwise splitting of its action. -/
def FoldedGraph.ofAction (full half : Graph V E) (side plane : Finset V) (flip : V ≃ V)
    (invol : ∀ x, flip (flip x) = x) (fixed : ∀ x ∈ plane, flip x = x)
    (disjoint : Disjoint side plane) (opposite : ∀ x ∈ side, flip x ∉ side)
    (cover : ∀ x, x ∈ side ∨ x ∈ plane ∨ flip x ∈ side)
    (inner : ∀ S ⊆ side, ∀ σ, half.action S σ = full.action S σ)
    (join : ∀ S ⊆ side, ∀ T ⊆ side, ∀ σ,
      full.action (S ∪ plane ∪ T.map flip.toEmbedding) σ =
        half.action (S ∪ plane) σ + half.action (T ∪ plane) (σ ∘ flip)) : FoldedGraph V E where
  full := full
  half := half
  side := side
  plane := plane
  flip := flip
  invol := invol
  fixed := fixed
  disjoint := disjoint
  opposite := opposite
  cover := cover
  inner S hS := half.Z_eq_of_action_eq full S (inner S hS)
  join := full.Z_eq_seam_of_action half side plane flip invol fixed opposite join

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
