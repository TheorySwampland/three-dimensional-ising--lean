module

public import OSReconstruction.SCV.DistributionalUniqueness
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient

/-! Boundary uniqueness for the components of a joint graph. The trace
may grow along the real line. Only continuous upper boundary values,
as in the local OS edge-of-the-wedge theorem, are used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set Filter Complex
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A continuous boundary trace on one future-directed line. -/
def UpperTrace (f : ℝ → E) : Prop :=
  ∃ F : ℂ → E, DifferentiableOn ℂ F EOW.UpperHalfPlane ∧
    ContinuousOn F {z : ℂ | 0 ≤ z.im} ∧ ∀ t : ℝ, F t = f t

namespace UpperTrace

variable {f : ℝ → E} {a b : ℝ}

theorem map {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (h : UpperTrace f) (T : E →L[ℂ] G) : UpperTrace (fun t => T (f t)) := by
  obtain ⟨F, hd, hc, he⟩ := h
  exact ⟨T ∘ F, T.differentiable.comp_differentiableOn hd,
    T.continuous.comp_continuousOn hc, fun t => congrArg T (he t)⟩

theorem scalar {g : ℝ → ℂ} (h : UpperTrace g)
    (hab : a < b) (hz : ∀ t ∈ Ioo a b, g t = 0) (t : ℝ) : g t = 0 := by
  obtain ⟨G, hd, hc, he⟩ := h
  have hcont (x : ℝ) : ContinuousWithinAt G {z : ℂ | 0 ≤ z.im} x := hc x (by simp)
  have hu := SCV.uniqueness_of_boundary_zero_on_interval a b hab hd
    (fun x ha hb => (he x).trans (hz x ⟨ha, hb⟩))
    (fun x _ _ => (hcont x).mono (fun w hy => (show 0 < w.im from hy).le))
    (fun x _ _ => (hcont x).mono (fun w hy => (show w.im = 0 from hy).ge))
  let m : ℝ := (a + b) / 2
  let r : ℝ := (b - a) / 2
  have hr : 0 < r := by unfold r; linarith
  let z : ℂ := m + (r / 2 : ℝ) * I
  have h₁ : z ∈ Metric.ball (m : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq]
    simp only [z, add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hr), half_lt_self hr]
  have h₂ : z ∈ EOW.UpperHalfPlane := by
    change 0 < z.im
    simpa [z] using half_pos hr
  have heq : G =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h₁, EOW.upperHalfPlane_isOpen.mem_nhds h₂]
      with w hw hw'
    exact hu w hw hw'
  have hp : IsPreconnected EOW.UpperHalfPlane :=
    (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected
  have hz' : EqOn G (fun _ => 0) EOW.UpperHalfPlane :=
    (hd.analyticOnNhd EOW.upperHalfPlane_isOpen).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hp h₂ heq
  have hs : Tendsto (fun s : ℝ => (t : ℂ) + s * I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
    have ht : Continuous (fun s : ℝ => (t : ℂ) + s * I) := by fun_prop
    simpa using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hmem : ∀ᶠ s : ℝ in 𝓝[>] 0, (t : ℂ) + s * I ∈ EOW.UpperHalfPlane := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    change 0 < ((t : ℂ) + s * I).im
    simpa using hs
  have ht := (hcont t).mono (show EOW.UpperHalfPlane ⊆ {z : ℂ | 0 ≤ z.im}
    from fun w hy => (show 0 < w.im from hy).le)
  have hv := ht.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hs, hmem⟩)
  rw [← he]
  exact tendsto_nhds_unique hv (tendsto_const_nhds.congr'
    (hmem.mono fun _ hw => (hz' hw).symm))

theorem eq_zero (h : UpperTrace f) (hab : a < b) (hz : ∀ t ∈ Ioo a b, f t = 0)
    (t : ℝ) : f t = 0 := by
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
  intro φ
  exact (h.map φ).scalar hab (fun s hs => by rw [hz s hs, map_zero]) t

/-- Vanishing in the quotient by a closed linear subspace propagates
from a real interval to the full real line. -/
theorem mem_closure (h : UpperTrace f) (S : Submodule ℂ E)
    (hab : a < b) (hz : ∀ t ∈ Ioo a b, f t ∈ S.topologicalClosure)
    (t : ℝ) : f t ∈ S.topologicalClosure := by
  let : IsClosed (S.topologicalClosure : Set E) := S.isClosed_topologicalClosure
  let T := S.topologicalClosure.mkQL
  have he (x : E) : T x = 0 ↔ x ∈ S.topologicalClosure :=
    Submodule.Quotient.mk_eq_zero _
  exact (he _).mp ((h.map T).eq_zero hab (fun s hs => (he _).mpr (hz s hs)) t)

end UpperTrace
end UniqueCFT.Diamond.Domain
end
