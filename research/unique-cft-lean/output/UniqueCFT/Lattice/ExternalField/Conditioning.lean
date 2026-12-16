module

public import UniqueCFT.Analysis.Odds
public import UniqueCFT.Lattice.ExternalField.PinFactor
public import UniqueCFT.Lattice.Mixing.Block
import Mathlib.Tactic.Ring

/-!
# Conditioning a two-block table on an additional pattern

The comparison constant may depend on the graph and the two observed
blocks. Uniformity in the external field is enough to keep that same
constant after fixing any other spins, with no change to the graph.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open Filter Topology ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

/-- Product inequalities pass to entrywise limits, including tables with
zero entries. -/
theorem CrossRatioBound.of_tendsto {A B I : Type*} {l : Filter I} [l.NeBot]
    {P : I → A → B → ℝ} {Q : A → B → ℝ} {C : ℝ}
    (ht : ∀ a b, Tendsto (fun i => P i a b) l (𝓝 (Q a b)))
    (h : ∀ᶠ i in l, CrossRatioBound (P i) C) :
    CrossRatioBound Q C := by
  intro a a' b b'
  apply le_of_tendsto_of_tendsto ((ht a b).mul (ht a' b'))
    (tendsto_const_nhds.mul ((ht a b').mul (ht a' b)))
  filter_upwards [h] with i hi
  exact hi a a' b b'

variable {V : Type*} [Fintype V]

/-- The two-block weights with a third block fixed. No disjointness
is required for the definition or for the product inequality. -/
def pinnedBlockWeight (J : V → V → ℝ) (g : V → ℝ) (S T U : Finset V)
    (w : ↥U → Bool) (u : ↥S → Bool) (v : ↥T → Bool) : ℝ :=
  ∑ σ : V → Bool, if (fun x : ↥S => σ x.val) = u ∧ (fun y : ↥T => σ y.val) = v ∧
    (fun z : ↥U => σ z.val) = w then mass J g σ else 0

lemma pinnedBlockWeight_nonneg (J : V → V → ℝ) (g : V → ℝ) (S T U : Finset V)
    (w : ↥U → Bool) (u : ↥S → Bool) (v : ↥T → Bool) :
    0 ≤ pinnedBlockWeight J g S T U w u v := by
  apply Finset.sum_nonneg
  intro σ _
  split
  · exact (mass_pos J g σ).le
  · exact le_rfl

lemma pinnedBlockWeight_pos (J : V → V → ℝ) (g : V → ℝ) (S T U : Finset V)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (w : ↥U → Bool) (u : ↥S → Bool) (v : ↥T → Bool) :
    0 < pinnedBlockWeight J g S T U w u v := by
  let σ : V → Bool := fun i =>
    if hi : i ∈ S then u ⟨i, hi⟩ else if hj : i ∈ T then v ⟨i, hj⟩
    else if hk : i ∈ U then w ⟨i, hk⟩ else false
  have hS : (fun x : ↥S => σ x.val) = u := by
    funext x
    simp [σ, x.property]
  have hT : (fun y : ↥T => σ y.val) = v := by
    funext y
    have hy : y.val ∉ S := fun hs => Finset.disjoint_left.mp hST hs y.property
    simp [σ, hy, y.property]
  have hU : (fun z : ↥U => σ z.val) = w := by
    funext z
    have hzs : z.val ∉ S := fun hs => Finset.disjoint_left.mp hSU hs z.property
    have hzt : z.val ∉ T := fun ht => Finset.disjoint_left.mp hTU ht z.property
    simp [σ, hzs, hzt, z.property]
  unfold pinnedBlockWeight
  apply Finset.sum_pos'
  · intro τ _
    split
    · exact (mass_pos J g τ).le
    · exact le_rfl
  · exact ⟨σ, Finset.mem_univ _, by simp [hS, hT, hU, mass_pos]⟩

/-- Taking the field on the additional block to infinity recovers each
unnormalized conditional weight after a common rescaling. -/
theorem tendsto_pinnedBlockWeight (J : V → V → ℝ) (g : V → ℝ) (S T U : Finset V)
    (w : ↥U → Bool) (u : ↥S → Bool) (v : ↥T → Bool) :
    Tendsto (fun t => Real.exp (-t * U.card) * blockWeight J (g + patternField U w t) S T u v)
      atTop (𝓝 (pinnedBlockWeight J g S T U w u v)) := by
  simp only [blockWeight, pinnedBlockWeight, Finset.mul_sum]
  apply tendsto_finsetSum
  intro σ _
  by_cases huv : (fun x : ↥S => σ x.val) = u ∧ (fun y : ↥T => σ y.val) = v
  · simp only [huv, true_and, ↓reduceIte]
    have hl := (tendsto_const_nhds (x := mass J g σ)).mul (tendsto_pinFactor U w σ)
    rw [mul_ite, mul_one, mul_zero] at hl
    refine hl.congr fun t => ?_
    rw [mass_field_add, pinFactor]
    ring
  · simpa only [← and_assoc, huv, false_and, ↓reduceIte, mul_zero] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℝ)))

/-- A bound valid for all finite real fields also holds with arbitrary
additional sites fixed, with the very same comparison constant. -/
theorem crossRatioBound_pinnedBlockWeight (J : V → V → ℝ) (g : V → ℝ) (S T U : Finset V)
    (w : ↥U → Bool) {C : ℝ} (hC : ∀ g, CrossRatioBound (blockWeight J g S T) C) :
    CrossRatioBound (pinnedBlockWeight J g S T U w) C := by
  apply CrossRatioBound.of_tendsto
    (P := fun t u v => Real.exp (-t * U.card) * blockWeight J (g + patternField U w t) S T u v)
    (tendsto_pinnedBlockWeight J g S T U w)
  apply Eventually.of_forall
  intro t
  simpa only [mul_one] using (hC (g + patternField U w t)).reweight
    (fun _ => Real.exp (-t * U.card)) (fun _ => 1)
    (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)

end UniqueCFT.Mixing
end
