module

public import UniqueCFT.Entropy.Repair.Shoulder
public import UniqueCFT.Entropy.Repair.Motion
public import UniqueCFT.Entropy.Loop.Force
public import UniqueCFT.Entropy.Loop.Wing

/-! A concrete circular contact on the two-shoulder reference.
Both the isolated deficit and the gap are nonnegative and bounded.
The discarded ray is measured by its full height integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Real Set Metric MeasureTheory Filter Geometry

variable {S : Finset Site → ℝ} {M s u β φ : ℝ}

def diskCenter (s : ℝ) : ℂ := Complex.mk 0 (-s)

theorem disk_left (hs : 0 < s) (hb : 0 < β) (hp : β < π) :
    ball (diskCenter s) s ⊆ left s β := by
  intro z hz
  rw [mem_ball, ← sq_lt_sq₀ dist_nonneg hs.le, dist_eq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, diskCenter] at hz
  have hh : z.re ^ 2 < -z.im * (2*s - -z.im) := by
    dsimp only at hz
    linarith only [hz]
  have ht := (sq_nonneg _).trans_lt hh
  have hy : 0 < -z.im ∧ 0 < 2*s - -z.im := by
    rcases mul_pos_iff.mp ht with h | h
    · exact h
    linarith only [h.1,h.2,hs]
  refine ⟨neg_pos.mp hy.1, ?_⟩
  have ha : |z.re| < √(-z.im * (2*s - -z.im)) := by
    rw [lt_sqrt (abs_nonneg _), sq_abs]
    exact hh
  have he : √(-z.im * (2*s - -z.im)) ≤ abscissa s β (-z.im) := by
    unfold abscissa reach
    split
    · exact le_rfl
    exact circle_le_tangent hy.2.le (tan_pos_of_pos_of_lt_pi_div_two (half_pos hb)
      (by linarith)) hy.1.le
  exact (abs_lt.mp (ha.trans_le he)).1

theorem point_disk (hs : 0 < s) (hp : β < π) (hφ : φ ∈ Icc 0 β) :
    dist (-point s β (rise s φ)) (diskCenter s) = s := by
  rw [point_rise hs.le hp hφ, ← sq_eq_sq₀ dist_nonneg hs.le, dist_eq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    diskCenter, asComplex, rise]
  dsimp only
  nlinarith only [congrArg (fun x => s ^ 2 * x) (sin_sq_add_cos_sq φ)]

/-- The drop from the disk pressure on the isolated left shoulder. -/
def isolated (S : Finset Site → ℝ) (s β φ : ℝ) : ℝ :=
  rootMean S s - TwoSided.pressure S (left s β) (-point s β (rise s φ))

theorem isolated_nonneg (h : StripEntropy S M) (he : ExteriorDecay S)
    (hs : 0 < s) (hb : 0 < β) (hp : β < π) (hφ : φ ∈ Icc 0 β) :
    0 ≤ isolated S s β φ := by
  rw [isolated, sub_nonneg, ← TwoSided.pressure_disk h.submod h.site he (point_disk hs hp hφ)]
  exact TwoSided.pressure_antitone h.submod h.site measurableSet_ball
    (left_measurableSet _ _) (disk_left hs hb hp) _

private theorem along (hm : SiteBound S M) {A : Set ℂ} (ha : MeasurableSet A)
    {f : ℝ → ℂ} (hf : Measurable f) (x y : ℝ) :
    IntervalIntegrable (fun t => TwoSided.pressure S A (f t)) volume x y := by
  have hu := TwoSided.measurable_pressure S (K := fun _ : ℝ => A) (measurable_snd ha) hf
  apply (intervalIntegrable_const (c := M)).mono_fun' hu.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs]
  exact TwoSided.pressure_bound hm A (f t)

theorem integrable_isolated (hm : SiteBound S M) (s β x y : ℝ) :
    IntervalIntegrable (isolated S s β) volume x y := by
  have hr : Continuous (rise s) := by unfold rise; fun_prop
  have hz : Measurable (fun t => -point s β (rise s t)) :=
    (measurable_point measurable_const measurable_const hr.measurable).neg
  exact (intervalIntegrable_const (c := rootMean S s)).sub
    (along hm (left_measurableSet s β) hz x y)

theorem integrable_gap (hm : SiteBound S M) (s u β x y : ℝ) :
    IntervalIntegrable (fun φ => fromLeft S s β u β (rise s φ)) volume x y := by
  have hr : Continuous (rise s) := by unfold rise; fun_prop
  have hu := measurable_fromLeft S (measurable_const (a := s)) (measurable_const (a := β))
    (measurable_const (a := u)) (measurable_const (a := β)) hr.measurable
  apply (intervalIntegrable_const (c := M+M)).mono_fun' hu.aestronglyMeasurable
  filter_upwards with φ
  rw [Real.norm_eq_abs, fromLeft]
  exact (abs_sub _ _).trans (add_le_add (TwoSided.pressure_bound hm _ _)
    (TwoSided.pressure_bound hm _ _))

end UniqueCFT.Entropy.Sweep.Shoulder
end
