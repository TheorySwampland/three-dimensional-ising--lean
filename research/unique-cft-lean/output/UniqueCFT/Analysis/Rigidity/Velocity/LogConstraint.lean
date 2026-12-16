module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogGauge
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Clear the denominators of a linear combination of logarithmic
derivatives before taking its quadratic penalty. The resulting
constraint is analytic even where several factors vanish. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Metric Filter
open scoped Topology Classical

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : ι → E → ℝ) {r : ℝ}

def value (z : E × (ι → ℝ)) := ∑ i, z.2 i * Real.log (f i z.1)

def slope (z : E × (ι → ℝ)) : E →L[ℝ] ℝ :=
  ∑ i, (z.2 i / f i z.1) • fderiv ℝ (f i) z.1

def numerator (z : E × (ι → ℝ)) : E →L[ℝ] ℝ :=
  ∑ i, (z.2 i * ∏ j ∈ Finset.univ.erase i, f j z.1) • fderiv ℝ (f i) z.1

def constraint (r : ℝ) (z : E × (ι → ℝ)) :=
  (∏ i, f i z.1)^2 * (r^2 - quad z.1) * (2-weight z.2) - quad (numerator f z)

omit [FiniteDimensional ℝ E] in
theorem numerator_eq (z : E × (ι → ℝ)) (hn : ∀ i, f i z.1 ≠ 0) :
    numerator f z = (∏ i, f i z.1) • slope f z := by
  rw [numerator,slope,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul,← Finset.mul_prod_erase Finset.univ (fun j => f j z.1) (Finset.mem_univ i)]
  congr 1
  field_simp [hn i]

theorem constraint_pos (hr : 0 < r) :
    ∀ᶠ x in 𝓝 (0:E), ∀ w : ι → ℝ, (∑ i, (w i)^2) ≤ 1 → (∀ i, f i x ≠ 0) →
      (∑ i, (w i / f i x) • fderiv ℝ (f i) x) = 0 →
      (x,w) ∈ box r ∧ 0 < constraint f r (x,w) := by
  have ht : ∀ᶠ x in 𝓝 (0:E), quad x < r^2 :=
    (quad_analytic (0:E)).continuousAt.eventually (gt_mem_nhds (by rw [quad_zero]; positivity))
  filter_upwards [closedBall_mem_nhds (0:E) hr,ht] with x hx hu w hw hn h
  have hs : slope f (x,w) = 0 := h
  have hw' : weight w < 2 := lt_of_le_of_lt hw (by norm_num)
  have hp : (∏ i, f i x) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  refine ⟨⟨hx,hw'.le⟩,?_⟩
  rw [constraint,numerator_eq f _ hn,hs,smul_zero,quad_zero,sub_zero]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hp) (sub_pos.mpr hu)) (sub_pos.mpr hw')

variable (hf : ∀ i, AnalyticOnNhd ℝ (f i) (closedBall 0 r))
include hf

omit [FiniteDimensional ℝ E] in
theorem numerator_analytic : AnalyticOnNhd ℝ (numerator f) (box r) := by
  intro z hz
  unfold numerator
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hv : AnalyticAt ℝ (fun u : E × (ι → ℝ) => u.2 i) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt _).comp
      analyticAt_snd
  have hp : AnalyticAt ℝ (fun u : E × (ι → ℝ) =>
      ∏ j ∈ Finset.univ.erase i, f j u.1) z :=
    Finset.analyticAt_fun_prod _ (f := fun j (u : E × (ι → ℝ)) => f j u.1) fun j _ =>
      (hf j _ hz.1).comp analyticAt_fst
  exact (hv.mul hp).smul ((hf i _ hz.1).fderiv.comp analyticAt_fst)

theorem constraint_analytic : AnalyticOnNhd ℝ (constraint f r) (box r) := by
  intro z hz
  have hp : AnalyticAt ℝ (fun u : E × (ι → ℝ) => ∏ i, f i u.1) z :=
    Finset.analyticAt_fun_prod _ (f := fun i (u : E × (ι → ℝ)) => f i u.1) fun i _ =>
      (hf i _ hz.1).comp analyticAt_fst
  exact (((hp.pow 2).mul (analyticAt_const.sub
    ((quad_analytic _).comp analyticAt_fst))).mul
    (analyticAt_const.sub ((weight_analytic _).comp analyticAt_snd))).sub
      ((quad_analytic _).comp (numerator_analytic f hf _ hz))

end UniqueCFT.Rigidity.Velocity.LogBound
end
