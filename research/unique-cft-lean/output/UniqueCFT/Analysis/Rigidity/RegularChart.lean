module

public import UniqueCFT.Analysis.Rigidity.LeastJet
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Positivity

/-! Center contraction after changing analytic coordinates and moving
the base point. Only the first derivative of the coordinate change
must be invertible at the new base point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F f : E → E} {P : E →L[ℝ] E} {n : ℕ} {u y : E}

theorem localContraction_of_zero (h : ∀ᶠ x in 𝓝 (0:E), f x = 0) :
    LocalContraction (fun x => ‖f x‖) := by
  have hd : Nonempty (NormalSegments f) := by
    refine ⟨⟨0,1,⟨one_pos,le_rfl⟩,1,le_rfl,?_⟩⟩
    obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.mp h
    filter_upwards [ball_mem_nhds (0:E) hr] with x hx
    refine ⟨by simpa only [zero_apply,sub_zero] using hs x hx,by simp,?_⟩
    intro t ht
    have hm : t • x ∈ ball (0:E) r := by
      rw [mem_ball,dist_zero_right] at hx ⊢
      exact (TransverseOrder.norm_step ht x).trans_lt hx
    simp [hs _ hm]
  obtain ⟨d⟩ := hd
  exact d.localContraction

theorem straightens_of_invertible [CompleteSpace E] (hz : F 0 = 0)
    {L : E ≃L[ℝ] E} (hd : HasStrictFDerivAt F (L : E →L[ℝ] E) 0) : Straightens F := by
  let g := hd.localInverse F L 0
  obtain ⟨K,U,hU,hu⟩ := hd.exists_lipschitzOnWith
  obtain ⟨B,V,hV,hv⟩ := hd.to_localInverse.exists_lipschitzOnWith
  have hx : F ⁻¹' V ∈ 𝓝 (0:E) := hd.continuousAt hV
  have hg : ∀ᶠ x in 𝓝 (0:E), g (F x) = x := hd.eventually_left_inverse
  let C := max 1 (max (K:ℝ) B)
  refine ⟨hz,hd.map_nhds_eq_of_equiv.trans (congrArg _ hz),C,le_max_left _ _,g,
    U ∩ F ⁻¹' V ∩ {x | g (F x) = x},inter_mem (inter_mem hU hx) hg,?_⟩
  rintro x ⟨⟨hx,hx'⟩,he⟩
  refine ⟨he,?_⟩
  rintro y ⟨⟨hy,hy'⟩,he'⟩
  have hl : ‖g (F y)-g (F x)‖ ≤ (B:ℝ)*‖F y-F x‖ :=
    lipschitzOnWith_iff_norm_sub_le.mp hv hy' hx'
  change g (F x) = x at he
  change g (F y) = y at he'
  rw [he,he'] at hl
  exact ⟨(lipschitzOnWith_iff_norm_sub_le.mp hu hy hx).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)),
    hl.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
      (le_max_right _ _)) (norm_nonneg _))⟩

variable [FiniteDimensional ℝ E] {A : Set E}

namespace AnalyticSupport

variable (p : AnalyticSupport A)

def shifted (y x : E) := p.lift (p.read y+x)-y

theorem straightens : ∀ᶠ y in 𝓝 p.point, Straightens (p.shifted y) := by
  have ht : Tendsto p.read (𝓝 p.point) (𝓝 0) := by
    simpa only [p.zero] using p.analytic.continuousAt.tendsto
  have hi : (fderiv ℝ p.lift 0).IsInvertible :=
    ⟨p.jac.symm,p.lift_derivative.hasFDerivAt.fderiv.symm⟩
  have hp := p.analytic_lift.fderiv.continuousAt.eventually hi.eventually_nhds
  filter_upwards [p.lift_read,ht.eventually hp,ht.eventually p.analytic_lift.eventually_analyticAt]
    with y hy hI ha
  obtain ⟨L,hL⟩ := hI
  have hq : HasStrictFDerivAt p.lift (L : E →L[ℝ] E) (p.read y+0) := by
    rw [add_zero,hL]
    exact (ha.contDiffAt (n := 1)).hasStrictFDerivAt_fderiv one_ne_zero
  have hs := hq.comp 0 ((hasStrictFDerivAt_id (𝕜 := ℝ) (0:E)).const_add (p.read y))
  rw [ContinuousLinearMap.comp_id] at hs
  exact straightens_of_invertible (by simp [shifted,hy]) (L := L) (hs.sub_const y)

variable {p}

theorem contraction_near {r : ℝ} (hf : AnalyticOnNhd ℝ (f ∘ p.lift) (ball (0:E) r))
    (hn : 0 < n) (hP : ∀ x, P (P x) = P x) (hV : ∀ x, x-P x ∈ p.plane)
    (hz : ∀ k < n, ∀ z ∈ ball (0:E) r, z ∈ p.plane →
      ∀ w, P w = w → diagonal (f ∘ p.lift) k z w = 0)
    (hs : Straightens (p.shifted y))
    (hy : p.read y ∈ p.plane) (hr : p.read y ∈ ball (0:E) r)
    (ha : ∀ w, P w = w → w ≠ 0 → diagonal (f ∘ p.lift) n (p.read y) w ≠ 0) :
    LocalContraction (fun z => ‖f (y+z)‖) := by
  let g (x : E) := (f ∘ p.lift) (p.read y+x)
  have hg : AnalyticAt ℝ g 0 := (hf _ hr).comp_of_eq
    (analyticAt_const.add analyticAt_id) (add_zero _)
  have ht : Tendsto (fun x : E => p.read y+(x-P x)) (𝓝 0) (𝓝 (p.read y)) := by
    have hc : Continuous (fun x : E => p.read y+(x-P x)) :=
      continuous_const.add (continuous_id.sub P.continuous)
    simpa only [map_zero,sub_zero,add_zero] using hc.tendsto 0
  have hu : ∀ᶠ x in 𝓝 (0:E), ∀ k < n, diagonal g k (x-P x) (P x) = 0 := by
    filter_upwards [ht.eventually (isOpen_ball.eventually_mem hr)] with x hx k hk
    rw [diagonal,show g = (fun x => (f ∘ p.lift) (p.read y+x)) from rfl,
      iteratedFDeriv_comp_add_left]
    exact hz k hk _ hx (p.plane.add_mem hy (hV x)) _ (hP x)
  have hl : ∀ w, P w = w → w ≠ 0 → diagonal g n 0 w ≠ 0 := by
    intro w hw hw'
    rw [diagonal,show g = (fun x => (f ∘ p.lift) (p.read y+x)) from rfl,
      iteratedFDeriv_comp_add_left,add_zero]
    exact ha w hw hw'
  obtain ⟨d⟩ := order_of_normal_jet hg hn hP hu hl
  have he : (fun x => ‖f (y+x)‖) ∘ p.shifted y = fun x => ‖g x‖ := by
    funext x
    simp only [Function.comp_apply,shifted,add_sub_cancel,g]
  apply LocalContraction.transport (F := p.shifted y) _ (fun _ => norm_nonneg _) hs
  rw [he]
  exact d.segments.localContraction

end AnalyticSupport
end UniqueCFT.Rigidity
end
