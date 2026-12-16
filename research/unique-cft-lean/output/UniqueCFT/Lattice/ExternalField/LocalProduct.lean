module

public import UniqueCFT.Lattice.ExternalField.Family
public import UniqueCFT.Lattice.ExternalField.Separated
public import UniqueCFT.Lattice.Mixing.Covariance

/-!
# Joint comparison for a family of separated spin patches

The comparison with the product of the true marginals holds for
nonnegative functions, so that local independent randomization can
be integrated out before using it.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI

variable {ι V : Type*} [Fintype V] {I : Finset ι} {S : ι → Finset V}
    {J : V → V → ℝ} {g : V → ℝ} {C : ℝ}

/-- Separating one block from the union of the others at each step
suffices for comparison against the product law. -/
theorem SpinProductBound.of_crossRatioBound (hC : 1 ≤ C)
    (h : ∀ i ∈ I, ∀ K : Finset ι, K ⊆ I → i ∉ K →
      CrossRatioBound (blockWeight J g (S i) (K.biUnion S)) C) :
    SpinProductBound J g I S C := by
  intro F lF hF
  apply test_prod_le_pow (average J g) (average_nonneg_of_test J g) (average_const J g 1)
    I F hF (zero_le_one.trans hC)
  intro i hi K hK hnot
  exact average_mul_le_of_crossRatio (h i hi K hK hnot) hC (lF i hi)
    (SpinLocal.prod_biUnion fun j hj => lF j (hK hj))
    (hF i hi) (fun σ => Finset.prod_nonneg fun j hj => hF j (hK hj) σ)

/-- The event version uses the same dependence on the number of patches. -/
theorem SpinProductBound.joint (h : SpinProductBound J g I S C)
    (A : ι → Set (V → Bool))
    (hA : ∀ i ∈ I, ∀ σ τ : V → Bool, (∀ v ∈ S i, σ v = τ v) → (σ ∈ A i ↔ τ ∈ A i)) :
    average J g (fun σ => if σ ∈ ⋂ i ∈ I, A i then 1 else 0) ≤
      C ^ I.card * ∏ i ∈ I, average J g (fun σ => if σ ∈ A i then 1 else 0) := by
  let F := fun i σ => if σ ∈ A i then (1 : ℝ) else 0
  have hloc : ∀ i ∈ I, SpinLocal (S i) (F i) := by
    intro i hi σ τ hστ
    simp only [F, hA i hi σ τ hστ]
  have he : (fun σ => if σ ∈ ⋂ i ∈ I, A i then (1 : ℝ) else 0) =
      fun σ => ∏ i ∈ I, F i σ := by
    funext σ
    by_cases hs : σ ∈ ⋂ i ∈ I, A i
    · rw [ite_eq_left hs]
      exact (Finset.prod_eq_one fun i hi => ite_eq_left
        (Set.mem_iInter.mp (Set.mem_iInter.mp hs i) hi)).symm
    · rw [ite_eq_right hs]
      simp only [Set.mem_iInter, not_forall] at hs
      obtain ⟨i, hi, hnot⟩ := hs
      exact (Finset.prod_eq_zero hi (ite_eq_right hnot)).symm
  rw [he]
  exact h F hloc fun i _ σ => by unfold F; split <;> norm_num

/-- Each patch has bounded radius relative to the common separation.
The enclosing cubes are allowed to overlap. -/
def SeparatedPatches {D : Finset Site} (I : Finset ι) (S : ι → Finset ↥D) (k R : ℕ) : Prop :=
  (∀ i ∈ I, ∃ o : Site, ∀ x ∈ S i, latticeRadius (x.val - o) ≤ k * R) ∧
  (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, R ≤ latticeRadius (y.val - x.val))

/-- A single cutoff and comparison constant work for every number of
separated patches in every finite domain and every real background field.
The exponent is exactly the number of patches. -/
theorem exists_separated_product (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ {α : Type*} (D : Finset Site) (R : ℕ), b ≤ R →
      ∀ (U : Finset α) (P : α → Finset ↥D), SeparatedPatches U P k R → ∀ f : ↥D → ℝ,
        SpinProductBound (Harnack.coupling (graph D)) f U P C := by
  obtain ⟨b, A, hb, hA, h⟩ := exists_separated_crossRatio ν k hk
  refine ⟨b, A, hb, hA, ?_⟩
  intro α D R hR U P hP f
  let : DecidableEq ↥D := fun a b => Classical.propDecidable (a = b)
  apply SpinProductBound.of_crossRatioBound hA
  intro i hi K hK hnot
  obtain ⟨o, ho⟩ := hP.1 i hi
  refine h D o R hR (P i) (K.biUnion P) ho ?_ f
  intro x hx y hy
  obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
  exact hP.2 i hi j (hK hj) (fun he => hnot (he.symm ▸ hj)) x hx y hyj

end UniqueCFT.Mixing
end
