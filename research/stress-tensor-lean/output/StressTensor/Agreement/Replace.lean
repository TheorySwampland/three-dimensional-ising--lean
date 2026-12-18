module

public import QFTModel.Ising3D.Definition
public import UniqueCFT.Lattice.Mirror.Limit
public import UniqueCFT.Lattice.Mirror.Translate
import UniqueCFT.Lattice.ExternalField.Family

/-! A signed telescoping estimate for products of finite spin readings.
The complementary legs can independently use either cutoff. A different
support is allowed for each leg and for each cutoff. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open MeasureTheory UniqueCFT.Mixing QFTModel.Ising3D

variable {ι : Type*} {P Q : SpinConfiguration → ℝ}
    {X Y : ι → SpinConfiguration → ℝ}

/-- Some finite set of spin coordinates determines the reading. -/
def FiniteSpin (P : SpinConfiguration → ℝ) : Prop := ∃ S : Finset Site, SpinLocal S P

theorem FiniteSpin.mul (hP : FiniteSpin P) (hQ : FiniteSpin Q) :
    FiniteSpin (fun σ => P σ * Q σ) := by
  obtain ⟨S, hs⟩ := hP
  obtain ⟨T, ht⟩ := hQ
  exact ⟨_, hs.product ht⟩

theorem FiniteSpin.prod (s : Finset ι) (h : ∀ i ∈ s, FiniteSpin (X i)) :
    FiniteSpin (fun σ => ∏ i ∈ s, X i σ) := by
  classical
  choose! S hS using (show ∀ i ∈ s, ∃ S : Finset Site, SpinLocal S (X i) from h)
  exact ⟨_, SpinLocal.prod_biUnion (S := S) hS⟩

theorem FiniteSpin.integrable (hP : FiniteSpin P) (ν : CriticalState) :
    Integrable P ν.val.toMeasure := by
  obtain ⟨_, h⟩ := hP
  exact h.integrable ν.val

variable [DecidableEq ι]

/-- A replacement bound for any subproduct, with a separate allowance
for each changed leg. The sign is retained until after integration. -/
theorem replace_sum (ν : CriticalState) (s : Finset ι) {c : ι → ℝ}
    (hP : FiniteSpin P) (hX : ∀ i ∈ s, FiniteSpin (X i))
    (hY : ∀ i ∈ s, FiniteSpin (Y i))
    (hb : ∀ i ∈ s, ∀ G : ι → SpinConfiguration → ℝ,
      (∀ j, G j = X j ∨ G j = Y j) →
        |∫ σ, P σ * (X i σ - Y i σ) * (∏ j ∈ s.erase i, G j σ) ∂ν.val.toMeasure| ≤ c i) :
    |(∫ σ, P σ * (∏ j ∈ s, X j σ) ∂ν.val.toMeasure) -
      (∫ σ, P σ * (∏ j ∈ s, Y j σ) ∂ν.val.toMeasure)| ≤ ∑ i ∈ s, c i := by
  let G (t : Finset ι) (j : ι) := if j ∈ t then X j else Y j
  let I (t : Finset ι) := ∫ σ, P σ * (∏ j ∈ s, G t j σ) ∂ν.val.toMeasure
  have hg (t : Finset ι) (j) : G t j = X j ∨ G t j = Y j := by
    by_cases h : j ∈ t <;> simp [G, h]
  have hi (t : Finset ι) :
      Integrable (fun σ => P σ * ∏ j ∈ s, G t j σ) ν.val.toMeasure := by
    refine (hP.mul (FiniteSpin.prod s ?_)).integrable ν
    intro j hj
    rcases hg t j with h | h
    · rw [h]
      exact hX j hj
    rw [h]
    exact hY j hj
  have hdiff (t : Finset ι) (i : ι) (hi' : i ∈ s) (hit : i ∉ t) :
      |I (insert i t) - I t| ≤ c i := by
    unfold I
    rw [← integral_sub (hi (insert i t)) (hi t)]
    refine le_trans (le_of_eq (congrArg abs (integral_congr_ae ?_))) (hb i hi' (G t) (hg t))
    refine Filter.Eventually.of_forall fun σ => ?_
    have he : (∏ j ∈ s.erase i, G (insert i t) j σ) = ∏ j ∈ s.erase i, G t j σ := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [G, (Finset.mem_erase.mp hj).1]
    dsimp only
    rw [← Finset.mul_prod_erase s (fun j => G (insert i t) j σ) hi',
      ← Finset.mul_prod_erase s (fun j => G t j σ) hi', he,
      show G (insert i t) i = X i by simp [G], show G t i = Y i by simp [G, hit]]
    ring
  have partial_bound (t : Finset ι) (ht : t ⊆ s) : |I t - I ∅| ≤ ∑ i ∈ t, c i := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hit ih =>
      rw [Finset.sum_insert hit]
      exact (abs_sub_le _ (I t) _).trans
        (add_le_add (hdiff t i (ht (Finset.mem_insert_self ..)) hit)
          (ih (Finset.Subset.trans (Finset.subset_insert _ _) ht)))
  have he (σ) : (∏ j ∈ s, G s j σ) = ∏ j ∈ s, X j σ :=
    Finset.prod_congr rfl fun j hj => by simp only [G, ite_eq_left hj]
  simpa only [I, he, show G ∅ = Y by funext j; simp [G]] using partial_bound s (Finset.Subset.refl _)

/-- The version with a common allowance for all changed legs. -/
theorem replace_product (ν : CriticalState) (s : Finset ι) {C : ℝ}
    (hP : FiniteSpin P) (hX : ∀ i ∈ s, FiniteSpin (X i))
    (hY : ∀ i ∈ s, FiniteSpin (Y i))
    (hb : ∀ i ∈ s, ∀ G : ι → SpinConfiguration → ℝ,
      (∀ j, G j = X j ∨ G j = Y j) →
        |∫ σ, P σ * (X i σ - Y i σ) * (∏ j ∈ s.erase i, G j σ) ∂ν.val.toMeasure| ≤ C) :
    |(∫ σ, P σ * (∏ j ∈ s, X j σ) ∂ν.val.toMeasure) -
      (∫ σ, P σ * (∏ j ∈ s, Y j σ) ∂ν.val.toMeasure)| ≤ (s.card : ℝ) * C := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    replace_sum ν s (c := fun _ => C) hP hX hY hb

end StressTensor.Agreement
end
