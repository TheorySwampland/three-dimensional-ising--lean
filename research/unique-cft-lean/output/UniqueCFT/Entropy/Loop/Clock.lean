module

public import UniqueCFT.Entropy.Loop.Aperture

/-! Entry time of a site into the rotating cap. During the first
quarter-turn the radial hit intervals stay on a single argument branch.
Membership in the new layer is an exact half-open time condition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Real Metric MeasureTheory

def clock (d r : ℝ) (z : ℂ) : ℝ := z.arg - aperture d r ‖z‖

def tracePoint (d r θ ρ : ℝ) : ℂ := orbit ρ (θ + aperture d r ρ)

def layer (d r a b : ℝ) : Set ℂ := region d r 0 b \ region d r 0 a

theorem layer_window (d r a b : ℝ) : Window (layer d r a b) :=
  (window _ _ _ _).sdiff (window _ _ _ _)

theorem measurable_aperture (d r : ℝ) : Measurable (aperture d r) := by
  unfold aperture cutCos
  apply continuous_arccos.measurable.comp
  fun_prop

theorem measurable_clock (d r : ℝ) : Measurable (clock d r) :=
  Complex.measurable_arg.sub ((measurable_aperture _ _).comp measurable_norm)

theorem orbit_arg (z : ℂ) : orbit ‖z‖ z.arg = z := by
  rw [orbit, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

variable {d r a b φ ρ : ℝ} {z : ℂ}

theorem arg_orbit (hp : 0 < ρ) (hφ : φ ∈ Ioc (-π) π) : (orbit ρ φ).arg = φ := by
  rw [orbit, Complex.arg_ofReal_mul hp, Circle.coe_exp, Complex.arg_exp_mul_I, toIocMod_eq_self]
  simpa only [show -π + 2 * π = π by ring] using hφ

theorem Gap.prefix (h : Gap d r) (hb : b ∈ Icc 0 (π/2)) :
    z ∈ region d r 0 b ↔ ‖z‖ ∈ radial d r ∧
      -aperture d r ‖z‖ < z.arg ∧ clock d r z < b := by
  have he {θ : ℝ} (hr : ‖z‖ ∈ radial d r) (ht : θ ∈ Icc 0 b) :
      dist z (orbit d θ) < r ↔ |z.arg - θ| < aperture d r ‖z‖ := by
    simpa only [orbit_arg] using h.disk_iff hr z.arg_mem_Ioc
      (show θ ∈ Icc 0 (π / 2) from ⟨ht.1, ht.2.trans hb.2⟩)
  rw [mem, clock]
  constructor
  · rintro ⟨θ, ht, hs⟩
    have h₁ := dist_triangle z (orbit d θ) 0
    have h₂ := dist_triangle_left (orbit d θ) 0 z
    simp only [dist_zero_right, orbit_norm h.large] at h₁ h₂
    have hr : ‖z‖ ∈ radial d r := ⟨by linarith, by linarith⟩
    obtain ⟨hu, hv⟩ := abs_lt.mp ((he hr ht).mp hs)
    exact ⟨hr, by linarith [ht.1], by linarith [ht.2]⟩
  · rintro ⟨hr, hl, ht⟩
    have hp := (h.aperture_bounds hr).1
    rcases le_total z.arg 0 with hu | hu
    · refine ⟨0, ⟨le_rfl, hb.1⟩, (he hr ⟨le_rfl, hb.1⟩).mpr
        (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
    rcases le_total z.arg b with hv | hv
    · exact ⟨z.arg, ⟨hu, hv⟩, (he hr ⟨hu, hv⟩).mpr (by simpa only [sub_self, abs_zero] using hp)⟩
    exact ⟨b, ⟨hb.1, le_rfl⟩, (he hr ⟨hb.1, le_rfl⟩).mpr
      (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩

theorem Gap.layer_iff (h : Gap d r) (ha : a ∈ Icc 0 (π/2)) (hb : b ∈ Icc 0 (π/2)) :
    z ∈ layer d r a b ↔ ‖z‖ ∈ radial d r ∧ clock d r z ∈ Ico a b := by
  rw [layer, mem_sdiff, h.prefix hb, h.prefix ha]
  constructor
  · rintro ⟨⟨hr, hs, ht⟩, hn⟩
    exact ⟨hr, le_of_not_gt (fun hl => hn ⟨hr, hs, hl⟩), ht⟩
  · rintro ⟨hr, hl, hu⟩
    have hp := (h.aperture_bounds hr).1
    refine ⟨⟨hr, ?_, hu⟩, fun ht => hl.not_gt ht.2.2⟩
    unfold clock at hl
    linarith [ha.1]

theorem Gap.entry_dist (h : Gap d r) (hr : ‖z‖ ∈ radial d r) :
    dist z (orbit d (clock d r z)) = r := by
  simpa only [clock, sub_add_cancel, orbit_arg] using h.hit hr (clock d r z)

theorem Gap.trace_clock (h : Gap d r) (hb : b ∈ Icc 0 (π/2)) (hr : ρ ∈ radial d r) :
    clock d r (tracePoint d r b ρ) = b := by
  have ht := h.aperture_bounds hr
  have hu : b + aperture d r ρ ∈ Ioc (-π) π :=
    ⟨by linarith [hb.1, ht.1, pi_pos], by linarith [hb.2, ht.2]⟩
  rw [tracePoint, clock, arg_orbit (h.radius hr) hu, orbit_norm (h.radius hr), add_sub_cancel_right]

end UniqueCFT.Entropy.Sweep.ArcLoop
end
