module

public import UniqueCFT.Entropy.Repair.Rescale

/-! The vertical integral of the gain converges to speed times pressure.
Both choices of comparison pressure have this limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.CapGraph Sweep Filter Set MeasureTheory
open scoped Topology

variable {S : Finset Site → ℝ} {M : ℝ} {g : CapGraph} {C : Set (ℂ × ℝ)}
  {F G : ℝ → Set ℂ} {x w : ℝ}

private theorem below {u R : ℝ} (hu : |u| ≤ R) (v : ℝ) :
    (∫ w in Ioo (-R) R, (Iio u).indicator (fun _ => v) w) = (u + R) * v := by
  have he : Ioo (-R) R ∩ Iio u = Ioo (-R) u := by
    ext w
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le (abs_le.mp hu).2⟩, h.2⟩⟩
  rw [setIntegral_indicator measurableSet_Iio, he, setIntegral_const, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr (abs_le.mp hu).1), smul_eq_mul, sub_neg_eq_add]

theorem pulse_integral (S : Finset Site → ℝ) (hx : |x| < g.T / 2) :
    (∫ w in Ioo (-(5 * g.T)) (5 * g.T), pulse S g x w) =
      g.speed x * pressure S g.body (g.edge x) := by
  have hu : |g.speed x| ≤ 5 * g.T := (g.speed_bound hx.le).trans (by linarith [g.pos])
  have hz : |(0 : ℝ)| ≤ 5 * g.T := by rw [abs_zero]; linarith [g.pos]
  have hi : Integrable (fun _ : ℝ => pressure S g.body (g.edge x))
      (volume.restrict (Ioo (-(5 * g.T)) (5 * g.T))) := integrable_const _
  unfold pulse
  rw [integral_sub (hi.indicator measurableSet_Iio) (hi.indicator measurableSet_Iio),
    below hu, below hz]
  ring

def fiber (S : Finset Site → ℝ) (g : CapGraph) (F G : ℝ → Set ℂ) (h x : ℝ) : ℝ :=
  ∫ w in Ioo (-(5 * g.T)) (5 * g.T), gain S g.body (g.moved h) (F h) (G h) (g.offset x w h)

theorem measurable_plane (S : Finset Site → ℝ) (f : Between g F) (q : Between g G) (h : ℝ) :
    Measurable (fun p : ℝ × ℝ => gain S g.body (g.moved h) (F h) (G h)
      (g.offset p.1 p.2 h)) := by
  have ho : Continuous (fun p : ℝ × ℝ => g.offset p.1 p.2 h) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk
      ((g.lip.continuous.comp continuous_fst).add (continuous_const.mul continuous_snd)))
  exact (measurable_gain S (window_body g) (window_moved g h) (f.window h)
    (q.window h)).comp ho.measurable

theorem measurable_fiber (S : Finset Site → ℝ) (f : Between g F) (q : Between g G) (h : ℝ) :
    Measurable (fiber S g F G h) :=
  (measurable_plane S f q h).stronglyMeasurable.integral_prod_right.measurable

theorem fiber_bound (hm : SiteBound S M) (g : CapGraph) (F G : ℝ → Set ℂ) (h x : ℝ) :
    ‖fiber S g F G h x‖ ≤ volume.real (Ioo (-(5 * g.T)) (5 * g.T)) * M := by
  rw [fiber, ← smul_eq_mul (_ : ℝ) M, ← setIntegral_const]
  exact norm_integral_le_of_norm_le (integrable_const _)
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact gain_bound hm _ _ _ _ _)

theorem fiber_limit (f : Between g F) (q : Between g G) (hm : SiteBound S M)
    (hc : g.Supported C) (hx : |x| < g.T / 2) (he : ∀ c ∈ C, g.edge x ≠ c.1)
    (hd : DifferentiableAt ℝ g.height x) :
    Tendsto (fun h => fiber S g F G h x) (𝓝[>] 0)
      (𝓝 (g.speed x * pressure S g.body (g.edge x))) := by
  rw [← pulse_integral S hx]
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun h w => gain S g.body (g.moved h) (F h) (G h) (g.offset x w h))
    (f := pulse S g x) (μ := volume.restrict (Ioo (-(5 * g.T)) (5 * g.T))) (fun _ => M)
  · exact Eventually.of_forall fun h =>
      ((measurable_plane S f q h).comp measurable_prodMk_left).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]
      exact gain_bound hm _ _ _ _ _
  · exact integrable_const _
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (g.speed x))] with w hw
  exact gain_limit f q hm hc hx he hd hw

end UniqueCFT.Entropy.Repair
end
