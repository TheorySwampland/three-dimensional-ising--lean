module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveProbe
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same velocity tracks every sampled displacement and every
sampled value of the analytic residual. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set Metric Filter LogBound
open scoped Topology RealInnerProductSpace Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {f : E → E} {η : ℝ}

theorem field (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ p : ι → E, (∀ i, p i ∈ closedBall 0 R) →
      ∃ V : ι → E, (∀ i, ‖f (p i)‖ ≤ 1 ∧ DifferentiableAt ℝ f (p i) ∧
        ‖fderiv ℝ f (p i) (V i) - frequency (f (p i)) • f (p i)‖ ≤ C * ‖f (p i)‖ ∧
        ‖V i - frequency (p i) • p i‖ ≤ C * ‖p i‖) ∧
        ∀ i j, ‖V i - V j - frequency (p i - p j) • (p i - p j)‖ ≤ C * ‖p i - p j‖ := by
  let P : ι → (ι → E) →L[ℝ] E := fun i => ContinuousLinearMap.proj i
  let A : ι ⊕ (ι × ι) → (ι → E) →L[ℝ] E := Sum.elim P (fun ij => P ij.1 - P ij.2)
  let B : ι ⊕ (ι ⊕ (ι × ι)) → (ι → E) → E := Sum.elim (fun i => f ∘ P i) (fun j => A j)
  have ha : ∀ i, AnalyticAt ℝ (B i) 0 := by
    rintro (i|j)
    · exact hf.comp_of_eq ((P i).analyticAt _) (map_zero _)
    exact (A j).analyticAt _
  obtain ⟨C,hC,h⟩ := probes B ha
  have hs : ∀ᶠ x in 𝓝 (0:E), ‖f x‖ ≤ 1 ∧ AnalyticAt ℝ f x :=
    (hf.continuousAt.norm.eventually
      (ge_mem_nhds (by simp [hz]))).and hf.eventually_analyticAt
  have hh : ∀ᶠ p in 𝓝 (0:ι → E), ∀ i, ‖f (p i)‖ ≤ 1 ∧ AnalyticAt ℝ f (p i) :=
    eventually_all.mpr fun i =>
      ((P i).continuous.tendsto' 0 0 (map_zero _)).eventually hs
  obtain ⟨R,hR,hp⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (h.and hh)
  refine ⟨C,hC,R,hR,fun p hsmall => ?_⟩
  have hpc : p ∈ closedBall (0:ι → E) R :=
    mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hR.le).mpr
      fun i => mem_closedBall_zero_iff.mp (hsmall i))
  obtain ⟨⟨V,hv⟩,hd⟩ := hp hpc
  have he (j) : ‖A j V - frequency (A j p) • A j p‖ ≤ C * ‖A j p‖ := by
    have hy := hv (.inr j)
    change ‖fderiv ℝ (A j) p V - _‖ ≤ _ at hy
    rw [(A j).hasFDerivAt.fderiv] at hy
    exact hy
  refine ⟨V,fun i => ⟨(hd i).1,(hd i).2.differentiableAt,?_,he (.inl i)⟩,
    fun i j => he (.inr (i,j))⟩
  have hy := hv (.inl i)
  change ‖fderiv ℝ (f ∘ P i) p V - _‖ ≤ _ at hy
  have hi : AnalyticAt ℝ f (P i p) := (hd i).2
  rw [(hi.differentiableAt.hasFDerivAt.comp p (P i).hasFDerivAt).fderiv] at hy
  exact hy

theorem bounded_field (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ p : ι → E, (∀ i, p i ∈ closedBall 0 R) →
      ∃ V : ι → E, (∀ i, (-Real.log (‖f (p i)‖^2) - C) * ‖f (p i)‖^2 ≤
          fderiv ℝ (fun y => ‖f y‖^2) (p i) (V i) ∧
        ‖fderiv ℝ f (p i) (V i)‖ ≤ C * ‖f (p i)‖^(1-η) ∧
        ‖V i - frequency (p i) • p i‖ ≤ C * ‖p i‖) ∧
        ∀ i j, ‖V i - V j - frequency (p i - p j) • (p i - p j)‖ ≤ C * ‖p i - p j‖ := by
  obtain ⟨C,hC,R,hR,h⟩ := field (ι := ι) hf hz
  let K := 2*C + 1/η
  have hc := zero_le_one.trans hC
  have hk : 2*C ≤ K := le_add_of_nonneg_right (by positivity)
  have hk' : C ≤ K := by linarith only [hc,hk]
  refine ⟨K,hC.trans hk',R,hR,fun p hp => ?_⟩
  obtain ⟨V,hv,hd⟩ := h p hp
  refine ⟨V,fun i => ?_,fun i j => (hd i j).trans (mul_le_mul_of_nonneg_right hk' (norm_nonneg _))⟩
  obtain ⟨hs,ha,he,hi⟩ := hv i
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hk _) (sq_nonneg _)).trans
    (energy_le ha he),(power_le hc hη hs he).trans
      (mul_le_mul_of_nonneg_right (add_le_add_left (by linarith only [hc] : C ≤ 2*C) _) (by positivity)),
    hi.trans (mul_le_mul_of_nonneg_right hk' (norm_nonneg _))⟩

end UniqueCFT.Rigidity.Velocity.Grove
end
