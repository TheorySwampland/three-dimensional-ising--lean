module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import NonzeroQFT.RegularityPropagation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-! Smooth the branches by a positive unit bump in real time only.
The bound in terms of the imaginary height is unchanged by averaging. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Side

open Filter MeasureTheory Complex Metric
open scoped Topology SchwartzMap
open ConstructiveQFT.Model.Ising3D.ScalingLimit (differentiableOn_integral_of_bounded_holomorphic)

variable {G : ℂ → ℂ} {R C : ℝ} {N : ℕ} {b : ContDiffBump (0 : ℝ)} {z : ℂ}

def average (G : ℂ → ℂ) (b : ContDiffBump (0 : ℝ)) (z : ℂ) : ℂ :=
  ∫ t : ℝ, G (z + t) * (b.normed volume t : ℂ)

theorem bump_radius {t : ℝ} (ht : t ∈ tsupport (b.normed volume)) : |t| ≤ b.rOut := by
  rwa [b.tsupport_normed_eq, mem_closedBall, Real.dist_eq, sub_zero] at ht

private theorem translates (hb : b.rOut ≤ R / 4) (hz : z ∈ offAxis (R / 2))
    {t : ℝ} (ht : t ∈ tsupport (b.normed volume)) : z + (t : ℂ) ∈ offAxis R := by
  refine ⟨(norm_add_le _ _).trans_lt ?_, by simpa only [add_im, ofReal_im, add_zero] using hz.2⟩
  rw [norm_real, Real.norm_eq_abs]
  linarith only [hz.1, bump_radius ht, hb, b.rOut_pos]

private theorem joint (hg : DifferentiableOn ℂ G (offAxis R)) (hb : b.rOut ≤ R / 4) :
    ContinuousOn (fun p : ℂ × ℝ => G (p.1 + p.2) * (b.normed volume p.2 : ℂ))
      (offAxis (R / 2) ×ˢ tsupport (b.normed volume)) := by
  have hc : Continuous (fun p : ℂ × ℝ => p.1 + (p.2 : ℂ)) :=
    continuous_fst.add (continuous_ofReal.comp continuous_snd)
  have hw : Continuous (fun p : ℂ × ℝ => (b.normed volume p.2 : ℂ)) :=
    continuous_ofReal.comp (b.continuous_normed.comp continuous_snd)
  have hmap : Set.MapsTo (fun p : ℂ × ℝ => p.1 + (p.2 : ℂ))
      (offAxis (R / 2) ×ˢ tsupport (b.normed volume)) (offAxis R) :=
    fun _ hp => translates hb hp.1 hp.2
  exact (hg.continuousOn.comp hc.continuousOn hmap).mul hw.continuousOn

private theorem integral_mem (hg : DifferentiableOn ℂ G (offAxis R)) (hb : b.rOut ≤ R / 4)
    (hz : z ∈ offAxis (R / 2)) :
    Integrable (fun t : ℝ => G (z + t) * (b.normed volume t : ℂ)) := by
  have hc : Continuous (fun t : ℝ => G (z + t) * (b.normed volume t : ℂ)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    by_cases ht : t ∈ tsupport (b.normed volume)
    · have ha : Continuous (fun u : ℝ => z + (u : ℂ)) := continuous_const.add continuous_ofReal
      exact ((hg.continuousOn.continuousAt ((isOpen_offAxis R).mem_nhds (translates hb hz ht))).comp
        (f := fun u : ℝ => z + (u : ℂ)) (x := t) ha.continuousAt).mul (continuous_ofReal.comp b.continuous_normed).continuousAt
    refine (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with u (hu : b.normed volume u = 0)
    rw [hu, ofReal_zero, mul_zero]
  exact hc.integrable_of_hasCompactSupport
    (b.hasCompactSupport_normed.comp_left Complex.ofReal_zero).mul_left

/-- Holomorphy uses only a compact family of real translates at a
positive distance from the diameter, locally at each point. -/
theorem average_holomorphic (hg : DifferentiableOn ℂ G (offAxis R)) (hb : b.rOut ≤ R / 4) :
    DifferentiableOn ℂ (average G b) (offAxis (R / 2)) := by
  let K := tsupport (b.normed volume)
  have hK : IsCompact K := b.hasCompactSupport_normed
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let A := fun w : ℂ => fun t : ℝ => G (w + t) * (b.normed volume t : ℂ)
  have hz' (w : ℂ) (t : ℝ) (ht : t ∉ K) : A w t = 0 := by
    have h0 : b.normed volume t = 0 := image_eq_zero_of_notMem_tsupport ht
    simp only [A, h0, ofReal_zero, mul_zero]
  have he : average G b = fun w => ∫ t in K, A w t := by
    funext w
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hz' w)).symm
  rw [he]
  intro w hw
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_offAxis _).mem_nhds hw)
  have hmap : ball w ε ⊆ offAxis (R / 2) := ball_subset_closedBall.trans hsub
  have hj : ContinuousOn A.uncurry (closedBall w ε ×ˢ K) :=
    (joint hg hb).mono fun _ h => ⟨hsub h.1, h.2⟩
  obtain ⟨B, hB⟩ := ((isCompact_closedBall w ε).prod hK).exists_bound_of_continuousOn hj
  have hd : DifferentiableOn ℂ (fun q => ∫ t in K, A q t) (ball w ε) := by
    refine differentiableOn_integral_of_bounded_holomorphic (H := A) (B := |B|) isOpen_ball
      (fun t => ?_) (fun q hq => (integral_mem hg hb (hmap hq)).aestronglyMeasurable.restrict)
      (fun q hq t => ?_)
    · by_cases ht : t ∈ K
      · exact (hg.comp (differentiableOn_id.add_const (t : ℂ))
          (fun _ h => translates hb (hmap h) ht)).mul_const _
      rw [show (fun q => A q t) = fun _ => (0 : ℂ) from funext fun q => hz' q t ht]
      exact differentiableOn_const _
    · by_cases ht : t ∈ K
      · exact (hB (q, t) ⟨ball_subset_closedBall hq, ht⟩).trans (le_abs_self _)
      rw [hz' q t ht, norm_zero]
      exact abs_nonneg _
  exact (hd.differentiableAt (ball_mem_nhds w hε)).differentiableWithinAt

/-- The bound holds with the original exponent and constant. -/
theorem average_bound (hb : b.rOut ≤ R / 4)
    (h : ∀ w : ℂ, ‖w‖ < R → w.im ≠ 0 → ‖G w‖ ≤ C * (|w.im| ^ N)⁻¹)
    (hz : z ∈ offAxis (R / 2)) : ‖average G b z‖ ≤ C * (|z.im| ^ N)⁻¹ := by
  let B := C * (|z.im| ^ N)⁻¹
  have hi : Integrable (fun t => b.normed volume t * B) := b.integrable_normed.mul_const B
  refine (norm_integral_le_of_norm_le hi (f := fun t : ℝ => G (z + t) * (b.normed volume t : ℂ))
    (Eventually.of_forall fun t => ?_)).trans_eq ?_
  · by_cases ht : t ∈ tsupport (b.normed volume)
    · have hu := translates hb hz ht
      have ht' := h _ hu.1 hu.2
      rw [add_im, ofReal_im, add_zero] at ht'
      rw [norm_mul, norm_real, Real.norm_of_nonneg (b.nonneg_normed t), mul_comm]
      exact mul_le_mul_of_nonneg_left ht' (b.nonneg_normed t)
    rw [image_eq_zero_of_notMem_tsupport ht, ofReal_zero, mul_zero, norm_zero, zero_mul]
  rw [integral_mul_const, b.integral_normed, one_mul]

/-- At nonreal points the shrinking averages recover the original
holomorphic branch, without any global measurability assumption on it. -/
theorem tendsto_average (hg : DifferentiableOn ℂ G (offAxis R))
    {b : ℕ → ContDiffBump (0 : ℝ)} (hb : ∀ n, (b n).rOut ≤ R / 4)
    (ht : Tendsto (fun n => (b n).rOut) atTop (𝓝 0)) (hz : z ∈ offAxis (R / 2)) :
    Tendsto (fun n => average G (b n) z) atTop (𝓝 (G z)) := by
  have hr : 0 < R := by linarith only [hb 0, (b 0).rOut_pos]
  have hz' : z ∈ offAxis R := ⟨hz.1.trans (half_lt_self hr), hz.2⟩
  have hc := hg.continuousOn.continuousAt ((isOpen_offAxis R).mem_nhds hz')
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc _ (half_pos hε)
  filter_upwards [ht.eventually_lt_const hδ] with n hn
  let u := b n
  have he : average G u z - G z =
      ∫ t : ℝ, (G (z + t) - G z) * (u.normed volume t : ℂ) := by
    have hi : Integrable (fun t => G z * (u.normed volume t : ℂ)) :=
      u.integrable_normed.ofReal.const_mul _
    simp_rw [sub_mul]
    rw [integral_sub (integral_mem hg (hb n) hz) hi, integral_const_mul,
      integral_complex_ofReal, u.integral_normed, ofReal_one, mul_one]
    rfl
  rw [dist_eq_norm, he]
  refine (norm_integral_le_of_norm_le (u.integrable_normed.mul_const (ε / 2))
    (f := fun t : ℝ => (G (z + t) - G z) * (u.normed volume t : ℂ))
    (Eventually.of_forall fun t => ?_)).trans_lt ?_
  · by_cases h : t ∈ tsupport (u.normed volume)
    · have ha : dist (z + t) z < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs]
        exact (bump_radius h).trans_lt hn
      rw [norm_mul, norm_real, Real.norm_of_nonneg (u.nonneg_normed t), mul_comm, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hd ha).le (u.nonneg_normed t)
    rw [image_eq_zero_of_notMem_tsupport h, ofReal_zero, mul_zero, norm_zero, zero_mul]
  rw [integral_mul_const, u.integral_normed, one_mul]
  exact half_lt_self hε

end StressTensor.IsingIII.WardCharge.Observable.Local.Side
end
