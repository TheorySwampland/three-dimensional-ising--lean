module

public import UniqueCFT.Analysis.Normal.Direction

/-! Passing the Fréchet derivative to a pointwise limit of uniformly
bounded holomorphic maps. The derivative operators converge on each
vector, which is sufficient even for an infinite-dimensional source. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Set Filter Metric Asymptotics
open scoped Topology

variable {J E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {x : E} {r M : ℝ} {f : E → F} {V : Set E}
    {l : Filter J} [l.NeBot] {Q : J → E → F}

theorem limit_ball (hr : 0 < r) (hd : ∀ j, DifferentiableOn ℂ (Q j) (ball x r))
    (hb : ∀ j, ∀ z ∈ ball x r, ‖Q j z‖ ≤ M)
    (hf : ∀ z ∈ ball x r, Tendsto (fun j => Q j z) l (𝓝 (f z))) :
    DifferentiableAt ℂ f x ∧
      ∀ v, Tendsto (fun j => fderiv ℂ (Q j) x v) l (𝓝 (fderiv ℂ f x v)) := by
  choose A hA using fun v => cauchy_map_iff_exists_tendsto.mp (derivative_cauchy hr hd hb hf v)
  let B : E →L[ℂ] F := ContinuousLinearMap.ofTendstoOfBoundedRange A
    (fun j => fderiv ℂ (Q j) x) (tendsto_pi_nhds.mpr hA)
    (isBounded_iff_forall_norm_le.mpr ⟨2*M/r,Set.forall_mem_range.mpr
      fun j => derivative_bound hr (hd j) (hb j)⟩)
  have he (z) (hz : z ∈ ball x r) :
      ‖f z - f x - B (z-x)‖ ≤ (4*M/r^2)*‖z-x‖^2 := by
    exact le_of_tendsto (((hf z hz).sub (hf x (mem_ball_self hr))).sub (hA (z-x))).norm
      (.of_forall fun j => quadratic hr (hd j) (hb j) hz)
  have hh : HasFDerivAt f B x := by
    rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
    intro c hc
    have hu : Tendsto (fun z => (4*M/r^2)*‖z-x‖) (𝓝 x) (𝓝 0) := by
      simpa only [sub_self,norm_zero,mul_zero,id_eq] using
        ((tendsto_id (α := E) (x := 𝓝 x)).sub_const x).norm.const_mul (4*M/r^2)
    filter_upwards [ball_mem_nhds _ hr,hu.eventually_le_const hc] with z hz hm
    exact (he z hz).trans (by rw [sq ‖z-x‖,← mul_assoc]; exact mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  rw [hh.fderiv]
  exact ⟨hh.differentiableAt,hA⟩

theorem limit_open (ho : IsOpen V) (hd : ∀ j, DifferentiableOn ℂ (Q j) V)
    (hb : ∀ j, ∀ z ∈ V, ‖Q j z‖ ≤ M)
    (hf : ∀ z ∈ V, Tendsto (fun j => Q j z) l (𝓝 (f z))) :
    DifferentiableOn ℂ f V ∧ ∀ z ∈ V, ∀ v,
      Tendsto (fun j => fderiv ℂ (Q j) z v) l (𝓝 (fderiv ℂ f z v)) := by
  have h (z) (hz : z ∈ V) :
      DifferentiableAt ℂ f z ∧ ∀ v,
        Tendsto (fun j => fderiv ℂ (Q j) z v) l (𝓝 (fderiv ℂ f z v)) := by
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho z hz
    exact limit_ball hr (fun j => (hd j).mono hs) (fun j _ hy => hb j _ (hs hy))
      (fun _ hy => hf _ (hs hy))
  exact ⟨fun z hz => (h z hz).1.differentiableWithinAt,fun z hz => (h z hz).2⟩

end UniqueCFT.NormalFamily
end
