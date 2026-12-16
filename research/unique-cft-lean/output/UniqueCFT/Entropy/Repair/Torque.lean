module

public import UniqueCFT.Entropy.Repair.Pulse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Rotation invariance forces zero integrated torque on the entire
replacement graph. Only stationarity, submodularity and a uniform site
bound are used. There is no regularity assumption on the pressure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.CapGraph Sweep Filter Set MeasureTheory
open scoped Topology

variable {S : Finset Site → ℝ} {M : ℝ} {g : CapGraph} {C : Set (ℂ × ℝ)}
  {F G : ℝ → Set ℂ} {x : ℝ}

theorem ae_regular (hc : g.Supported C) :
    ∀ᵐ x, DifferentiableAt ℝ g.height x ∧ ∀ c ∈ C, g.edge x ≠ c.1 := by
  have he : ∀ᵐ x : ℝ, ∀ c ∈ C, x ≠ c.1.re :=
    (eventually_all_finite hc.finite).mpr fun c _ => volume.ae_ne _
  filter_upwards [g.lip.ae_differentiableAt_real, he] with x hd hx
  exact ⟨hd, fun c h h' => hx c h (congrArg Complex.re h')⟩

theorem fixed_speed (hx : |x| < g.T / 2) (hd : DifferentiableAt ℝ g.height x)
    (ho : x < 0 ∨ g.b < x) : g.speed x = 0 := by
  have hh : ∀ᶠ y in 𝓝 x, y < 0 ∨ g.b < y := by
    rcases ho with ho | ho
    · exact (eventually_lt_nhds ho).mono fun _ h => Or.inl h
    exact (eventually_gt_nhds ho).mono fun _ h => Or.inr h
  have he : (fun y => g.height y ^ 2 + y ^ 2) =ᶠ[𝓝 x] (fun _ => g.T ^ 2) := by
    filter_upwards [hh, (continuous_abs.tendsto x).eventually (gt_mem_nhds hx)] with y hy hu
    rw [g.rest _ (le_of_lt hu) (hy.imp le_of_lt le_of_lt), diskHeight, Real.sq_sqrt,
      sub_add_cancel]
    have hs := sq_lt_sq' (abs_lt.mp hu).1 (abs_lt.mp hu).2
    linarith only [hs, sq_pos_of_pos g.pos]
  have h := (((hd.hasDerivAt.pow 2).add ((hasDerivAt_id' x).pow 2)).congr_of_eventuallyEq he.symm)
    |>.unique (hasDerivAt_const x (g.T ^ 2))
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
  unfold speed
  linarith only [h]

theorem torque_limit (f : Between g F) (q : Between g G) (hm : SiteBound S M)
    (hc : g.Supported C) :
    Tendsto (fun h => (∫ z, gain S g.body (g.moved h) (F h) (G h) z) / h) (𝓝[>] 0)
      (𝓝 (∫ x in Ioo (-(g.T / 2)) (g.T / 2), g.speed x * pressure S g.body (g.edge x))) := by
  have ht : Tendsto (fun h => ∫ x in Ioo (-(g.T / 2)) (g.T / 2), fiber S g F G h x)
      (𝓝[>] 0)
      (𝓝 (∫ x in Ioo (-(g.T / 2)) (g.T / 2), g.speed x * pressure S g.body (g.edge x))) := by
    apply tendsto_integral_filter_of_dominated_convergence (F := fiber S g F G)
      (fun _ => volume.real (Ioo (-(5 * g.T)) (5 * g.T)) * M)
    · exact Eventually.of_forall fun h => (measurable_fiber S f q h).aestronglyMeasurable
    · exact Eventually.of_forall fun h => Eventually.of_forall (fiber_bound hm g F G h)
    · exact integrable_const _
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (ae_regular hc)] with x hx he
    exact fiber_limit f q hm hc (abs_lt.mpr hx) he.2 he.1
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with h hh hs
  exact (rescale_gain hm hh hs (f.window h) (q.window h)).symm

/-- The disk contributes zero away from the modified arc. -/
theorem torque (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (hc : g.Supported C) :
    (∫ x in (0 : ℝ)..g.b, g.speed x * pressure S g.body (g.edge x)) = 0 := by
  have hu : Icc 0 g.b ⊆ Ioo (-(g.T / 2)) (g.T / 2) :=
    fun x hx => ⟨by linarith [hx.1, g.pos], by linarith [hx.2, g.pos, g.short]⟩
  rw [intervalIntegral.integral_of_le g.width.le, setIntegral_congr_set Ioc_ae_eq_Icc,
    ← setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hu]
  · apply le_antisymm
    · apply le_of_tendsto (torque_limit (rotating g) (common g) hm hc)
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hb := (bracket hs ht hm (window_body g) (window_moved g h)).1
      rw [average_moved, sub_self] at hb
      exact div_nonpos_of_nonpos_of_nonneg hb hh.le
    apply ge_of_tendsto (torque_limit (common g) (fixed g) hm hc)
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hb := (bracket hs ht hm (window_body g) (window_moved g h)).2
    rw [average_moved, sub_self] at hb
    exact div_nonneg hb hh.le
  filter_upwards [g.lip.ae_differentiableAt_real] with x hd hx
  have ho : x < 0 ∨ g.b < x := by
    by_contra! he
    exact hx.2 he
  rw [fixed_speed (abs_lt.mpr hx.1) hd ho, zero_mul]

end UniqueCFT.Entropy.Repair
end
