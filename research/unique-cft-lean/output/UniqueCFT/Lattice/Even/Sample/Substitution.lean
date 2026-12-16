module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Coordinatewise replacement in mixed moments

A fixed finite product permits one replacement at a time. Cauchy–Schwarz
only requires a uniform second moment of the complementary product and
a vanishing second moment of the change in the selected factor.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Sampling

open Filter MeasureTheory
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
  [Fintype ι] [DecidableEq ι]

private theorem product_cauchy {F G : Ω → ℝ} (hF : MemLp F 2 ρ) (hG : MemLp G 2 ρ) :
    |∫ x, F x * G x ∂ρ| ≤ Real.sqrt (∫ x, F x ^ 2 ∂ρ) * Real.sqrt (∫ x, G x ^ 2 ∂ρ) := by
  have hf : MemLp F (ENNReal.ofReal (2 : ℝ)) ρ := by simpa using hF
  have hg : MemLp G (ENNReal.ofReal (2 : ℝ)) ρ := by simpa using hG
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [abs_mul, Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.rpow_two, sq_abs] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg

/-- Use the replacement family on the specified coordinates. -/
def selectFactors (F G : ℕ → ι → Ω → ℝ) (j : ℕ) (s : Finset ι) (i : ι) :=
  if i ∈ s then G j i else F j i

omit [MeasurableSpace Ω] in
private lemma select_difference (F G : ℕ → ι → Ω → ℝ) (j : ℕ) {s : Finset ι}
    {i : ι} (hi : i ∉ s) (x : Ω) :
    (∏ l, selectFactors F G j (insert i s) l x) - (∏ l, selectFactors F G j s l x) =
      (G j i x - F j i x) *
        ∏ l ∈ Finset.univ.erase i, selectFactors F G j s l x := by
  have he : (∏ l ∈ Finset.univ.erase i, selectFactors F G j (insert i s) l x) =
      ∏ l ∈ Finset.univ.erase i, selectFactors F G j s l x := by
    refine Finset.prod_congr rfl fun l hl => ?_
    simp [selectFactors, (Finset.mem_erase.mp hl).1]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), he,
    ← Finset.mul_prod_erase Finset.univ (fun l => selectFactors F G j s l x)
      (Finset.mem_univ i), sub_mul]
  simp [selectFactors, hi]

theorem tendsto_prod_substitution [IsFiniteMeasure ρ] (F G : ℕ → ι → Ω → ℝ)
    (hm : ∀ j s t, MemLp (fun x => ∏ i ∈ t, selectFactors F G j s i x) 2 ρ)
    (hb : ∃ B : ℝ, ∀ᶠ j in atTop, ∀ s t : Finset ι,
      (∫ x, (∏ i ∈ t, selectFactors F G j s i x) ^ 2 ∂ρ) ≤ B)
    (hδ : ∀ i, Tendsto (fun j => ∫ x, (G j i x - F j i x) ^ 2 ∂ρ) atTop (𝓝 0))
    {m : ℝ} (hF : Tendsto (fun j => ∫ x, ∏ i, F j i x ∂ρ) atTop (𝓝 m)) :
    Tendsto (fun j => ∫ x, ∏ i, G j i x ∂ρ) atTop (𝓝 m) := by
  obtain ⟨B, hb⟩ := hb
  have h (s : Finset ι) : Tendsto (fun j =>
      ∫ x, ∏ i, selectFactors F G j s i x ∂ρ) atTop (𝓝 m) := by
    induction s using Finset.induction_on with
    | empty => simpa [selectFactors] using hF
    | @insert i s hi ih =>
      have hd := (hδ i).sqrt.mul_const (Real.sqrt B)
      rw [Real.sqrt_zero, zero_mul] at hd
      apply ih.congr_dist
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hd
      filter_upwards [hb] with j hj
      have hf : MemLp (F j i) 2 ρ := by
        simpa [selectFactors] using hm j ∅ {i}
      have hg : MemLp (G j i) 2 ρ := by
        simpa [selectFactors] using hm j {i} {i}
      rw [dist_comm, Real.dist_eq,
        ← integral_sub ((hm j (insert i s) Finset.univ).integrable (by norm_num))
          ((hm j s Finset.univ).integrable (by norm_num))]
      simp_rw [select_difference F G j hi]
      exact (product_cauchy (hg.sub hf) (hm j s (Finset.univ.erase i))).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hj s (Finset.univ.erase i)))
          (Real.sqrt_nonneg _))
  simpa [selectFactors] using h Finset.univ

end UniqueCFT.Sampling

end
