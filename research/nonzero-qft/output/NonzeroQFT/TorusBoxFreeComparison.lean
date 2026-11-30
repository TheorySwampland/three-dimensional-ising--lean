module

public import NonzeroQFT.GriffithsBox

/-! Add the remaining periodic bonds to an embedded free Ising cube. The
second Griffiths inequality increases its two-point function bond by bond. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

private def pairExponent {V : Type*} [DecidableEq V] (x y : V) : V → ℕ :=
  Pi.single x 1 + Pi.single y 1

private theorem monomial_pairExponent {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V) (σ : V → Bool) :
    FiniteSpin.monomial (pairExponent x y) σ = FiniteSpin.sign (σ x) * FiniteSpin.sign (σ y) := by
  have hsingle (z : V) : FiniteSpin.monomial (Pi.single z 1) σ = FiniteSpin.sign (σ z) := by
    unfold FiniteSpin.monomial
    rw [Finset.prod_eq_single z]
    · simp
    · intro v _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  rw [pairExponent, FiniteSpin.monomial_add, hsingle, hsingle]

/-- A free box with sites embedded in a finite periodic lattice, with bonds
indexed by the starting vertex and positive coordinate direction. -/
theorem boxExpectation_free_pair_le_periodicExpectation
    {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) (f : Site → V) (hf : Set.InjOn f (↑(box r) : Set Site))
    (next : V → Fin 3 → V)
    (hnext : ∀ b ∈ boxBonds r, f (boxBondTarget b) = next (f b.1) b.2)
    {β : ℝ} (hβ : 0 ≤ β) {x y : Site} (hx : x ∈ box r) (hy : y ∈ box r) :
    boxExpectation r β .free (fun σ => localSpin .free σ x * localSpin .free σ y) ≤
      (∑ σ : V → Bool, (FiniteSpin.sign (σ (f x)) * FiniteSpin.sign (σ (f y))) *
        Real.exp (β * ∑ v, ∑ j, FiniteSpin.sign (σ v) * FiniteSpin.sign (σ (next v j)))) /
      ∑ σ : V → Bool, Real.exp (β * ∑ v, ∑ j,
        FiniteSpin.sign (σ v) * FiniteSpin.sign (σ (next v j))) := by
  classical
  let emb : ↥(box r) ↪ V := ⟨fun z => f z.1, fun z w h => Subtype.ext (hf z.2 w.2 h)⟩
  let edge (b : BoxBond) : V × Fin 3 := (f b.1, b.2)
  let E := (boxBonds r).image edge
  let H (b : V × Fin 3) := pairExponent b.1 (next b.1 b.2)
  let J : V × Fin 3 → ℝ := fun _ => β
  let p := pairExponent (f x) (f y)
  let q := pairExponent (⟨x, hx⟩ : ↥(box r)) (⟨y, hy⟩ : ↥(box r))
  have hi : Set.InjOn edge (↑(boxBonds r) : Set BoxBond) := by
    intro b hb c hc hbc
    exact Prod.ext (hf (mem_boxBonds.mp hb).1 (mem_boxBonds.mp hc).1 (congrArg Prod.fst hbc))
      (congrArg (fun z : V × Fin 3 => z.2) hbc)
  have hw (σ : V → Bool) : FiniteSpin.boltzmann E H J σ =
      FiniteSpin.boltzmann (boxBonds r) (bondExponents r) (fun _ => β) (σ ∘ emb) := by
    unfold FiniteSpin.boltzmann E
    rw [Finset.sum_image hi]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    rw [bondExponents_eq_pair hb]
    change β * FiniteSpin.monomial (pairExponent (f b.1) (next (f b.1) b.2)) σ =
      β * FiniteSpin.monomial (pairExponent _ _) (σ ∘ emb)
    rw [monomial_pairExponent, monomial_pairExponent, ← hnext b hb]
    rfl
  have hp (σ : V → Bool) : FiniteSpin.monomial p σ = FiniteSpin.monomial q (σ ∘ emb) := by
    rw [show p = pairExponent _ _ by rfl, show q = pairExponent _ _ by rfl,
      monomial_pairExponent, monomial_pairExponent]
    rfl
  have hrestricted : FiniteSpin.expectation E H J p =
      FiniteSpin.expectation (boxBonds r) (bondExponents r) (fun _ => β) q := by
    obtain ⟨c, hc, hsum⟩ := sum_pullbackSpinConfig emb
    unfold FiniteSpin.expectation FiniteSpin.numerator
    simp_rw [hw, hp, FiniteSpin.monomial_zero, mul_one]
    rw [hsum (fun τ => FiniteSpin.boltzmann _ _ _ τ * FiniteSpin.monomial q τ),
      hsum (fun τ => FiniteSpin.boltzmann _ _ _ τ), mul_div_mul_left _ _ hc.ne']
  have hfree : FiniteSpin.expectation (boxBonds r) (bondExponents r) (fun _ => β) q =
      boxExpectation r β .free (fun σ => localSpin .free σ x * localSpin .free σ y) := by
    apply expectation_boxBonds_eq
    intro σ
    rw [show q = pairExponent _ _ by rfl, monomial_pairExponent]
    simp [localSpin, hx, hy, FiniteSpin.sign]
  rw [← hfree, ← hrestricted]
  refine (FiniteSpin.expectation_mono (Finset.subset_univ E) H J (fun _ _ => hβ) p).trans_eq ?_
  have hfull (σ : V → Bool) : FiniteSpin.boltzmann Finset.univ H J σ =
      Real.exp (β * ∑ v, ∑ j, FiniteSpin.sign (σ v) * FiniteSpin.sign (σ (next v j))) := by
    simp [FiniteSpin.boltzmann, H, J, monomial_pairExponent, Fintype.sum_prod_type, Finset.mul_sum]
  unfold FiniteSpin.expectation FiniteSpin.numerator
  simp_rw [hfull, FiniteSpin.monomial_zero, mul_one, show p = pairExponent _ _ by rfl,
    monomial_pairExponent]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
