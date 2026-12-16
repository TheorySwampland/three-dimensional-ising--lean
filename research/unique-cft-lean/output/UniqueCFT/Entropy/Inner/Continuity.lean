module

public import UniqueCFT.Entropy.Inner.Charge
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! With a cap root fixed, changing the length of the opposite arm
changes no sites near a given length for almost every orientation.
There is no exceptional front length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real
variable {S : Finset Site → ℝ} {b r v θ : ℝ} {z : ℂ}

private theorem left_boundary (hy : |z.im| < r)
    (he : -(v*r) - chord r z.im = z.re) :
    ‖z + ((v*r : ℝ) : ℂ)‖ = r := by
  have hr := (abs_nonneg _).trans_lt hy
  apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
  have hh : z.im ^ 2 < r ^ 2 := sq_lt_sq' (abs_lt.mp hy).1 (abs_lt.mp hy).2
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero, ← sq, ← sq,
    show z.re + v*r = -chord r z.im by linarith only [he], neg_sq,
    chord, Real.sq_sqrt (sub_nonneg.mpr hh.le), sub_add_cancel]

private theorem ae_no_left_boundary (hr : 0 < r) (hv : 0 ≤ v) (hz : 0 < z.re) :
    ∀ᵐ a ∂orientation, ∀ i : Site,
      |(position (rootSample a z) i).im| < r →
        -(v*r) - chord r (position (rootSample a z) i).im ≠
          (position (rootSample a z) i).re := by
  have hx : z + ((v*r : ℝ) : ℂ) ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h
    exact (add_pos_of_pos_of_nonneg hz (mul_nonneg hv hr.le)).ne h.symm
  rw [ae_all_iff]
  intro i
  by_cases hi : i = 0
  · subst i
    filter_upwards with a
    simp only [position_rootSample, map_zero, zero_add]
    intro hy
    linarith only [chord_pos hy, mul_nonneg hv hr.le, hz]
  have hw : embed i ≠ 0 := fun he => hi (embed_injective (he.trans (map_zero embed).symm))
  have he : ∀ᵐ a ∂orientation, ‖rotation a (embed i) + (z + ((v*r : ℝ) : ℂ))‖ ≠ r := by
    rw [ae_iff]
    simpa only [not_not] using (finite_shift_circle hw hx r).measure_zero orientation
  filter_upwards [he] with a ha
  intro hy h
  have he' := left_boundary hy h
  rw [position_rootSample, add_assoc] at he'
  exact ha he'

theorem ae_eventually_left_tube (hr : 0 < r) (hv : 0 ≤ v) (hz : 0 < z.re) :
    ∀ᵐ a ∂orientation, ∀ᶠ t in 𝓝 v,
      sites (rootSample a z) (tube r (-(t*r)) 0) =
        sites (rootSample a z) (tube r (-(v*r)) 0) := by
  filter_upwards [ae_no_left_boundary hr hv hz] with a ha
  let ω := rootSample a z
  let B := sites ω (tube r (-((v+1)*r)) 0)
  have hs (t : ℝ) (ht : t ≤ v+1) : sites ω (tube r (-(t*r)) 0) ⊆ B :=
    sites_mono (window_tube _ _ _).bounded
      (tube_mono (neg_le_neg (mul_le_mul_of_nonneg_right ht hr.le)) le_rfl _) _
  have ht : ∀ᶠ t in 𝓝 v, ∀ i ∈ B, i ∈ sites ω (tube r (-(t*r)) 0) ↔
      i ∈ sites ω (tube r (-(v*r)) 0) := by
    apply (eventually_all_finset B).mpr
    intro i _
    simp only [mem_sites (window_tube _ _ _).bounded, mem_tube]
    by_cases h : |(position ω i).im| < r
    · have hc : ContinuousAt (fun t : ℝ => -(t*r) - chord r (position ω i).im) v :=
        ((continuous_id.mul continuous_const).neg.sub continuous_const).continuousAt
      rcases lt_or_gt_of_ne (ha i h) with h₁ | h₁
      · filter_upwards [hc.eventually_lt continuousAt_const h₁] with t he
        exact and_congr Iff.rfl (and_congr (iff_of_true he h₁) Iff.rfl)
      · filter_upwards [continuousAt_const.eventually_lt hc h₁] with t he
        exact and_congr Iff.rfl (and_congr (iff_of_false he.not_gt h₁.not_gt) Iff.rfl)
    · simp only [h, false_and, iff_self, eventually_true]
  filter_upwards [ht, eventually_lt_nhds (lt_add_one v)] with t ht htv
  ext i
  exact ⟨fun hi => (ht i (hs t htv.le hi)).mp hi,
    fun hi => (ht i (hs v (lt_add_one v).le hi)).mpr hi⟩

/-- Move the root back to the disk center's coordinate system. -/
theorem frontDensity_capPoint (S : Finset Site → ℝ) (hr : 0 < r)
    (v : ℝ) (hθ : θ ∈ Ioo 0 π) :
    frontDensity S r (capPoint r (v*r) θ) =
      ∫ a, increment S 0 (sites (rootSample a (capPoint r 0 θ))
        (tube r (-(v*r)) 0)) ∂orientation := by
  rw [frontDensity, capTime_capPoint hr.le _ (Ioo_subset_Icc_self hθ)]
  apply integral_congr_ae
  filter_upwards with a
  apply congrArg (increment S 0)
  ext i
  rw [mem_sites (window_tube _ _ _).bounded, mem_sites (window_tube _ _ _).bounded,
    position_rootSample, position_rootSample, mem_tube, mem_tube]
  simp only [Complex.add_im, Complex.add_re, capPoint_im, capPoint_re, zero_add]
  exact and_congr Iff.rfl (and_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith))

theorem capDrop_continuousAt (hb : SiteBound S b) (hr : 0 < r)
    (hv : 0 ≤ v) (hθ : θ ∈ Ioo 0 π) :
    ContinuousAt (fun s => capDrop S r s θ) v := by
  have hz : 0 < (capPoint r 0 θ).re := by
    rw [capPoint_re, zero_add]
    exact mul_pos hr (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  let F (s : ℝ) (a : Circle) :=
    increment S 0 (sites (rootSample a (capPoint r 0 θ)) (tube r (-(s*r)) 0))
  have hm (s : ℝ) : Measurable (F s) :=
    (measurable_of_countable (increment S 0)).comp
      ((measurable_sites (window_tube _ _ _)).comp
        (measurable_rootSample.comp (measurable_id.prodMk measurable_const)))
  have hl : Tendsto (fun s => ∫ a, F s a ∂orientation) (𝓝 v)
      (𝓝 (∫ a, F v a ∂orientation)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F := F) (f := F v)
      (μ := orientation) (fun _ => b)
    · exact .of_forall fun s => (hm s).aestronglyMeasurable
    · exact .of_forall fun s => .of_forall fun a => by
        rw [Real.norm_eq_abs]
        exact hb _ _
    · exact integrable_const _
    · filter_upwards [ae_eventually_left_tube hr hv hz] with a ha
      exact tendsto_const_nhds.congr' (ha.mono fun _ he => congrArg (increment S 0) he.symm)
  simp only [capDrop, frontDensity_capPoint S hr _ hθ]
  exact continuousAt_const.sub hl

theorem capCharge_continuousAt (hb : SiteBound S b) (hr : 0 < r)
    (hv : 0 ≤ v) (hθ : θ ∈ Ioo 0 π) :
    ContinuousAt (fun s => capCharge S r s θ) v :=
  continuousAt_const.mul (capDrop_continuousAt hb hr hv hθ)

end UniqueCFT.Entropy.Sweep.Inner
end
