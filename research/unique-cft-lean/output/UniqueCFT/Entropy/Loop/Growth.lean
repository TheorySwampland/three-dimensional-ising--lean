module

public import UniqueCFT.Entropy.Loop.Sample

/-! Logarithmic growth of the physical loop profile. The sole growth
input beyond the disk and strip estimates is an upper bound for the
two-wing force at zero straight length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Real Set MeasureTheory Geometry

/-- The horizontal force is read as a function of the two lattice
radii and the angle. The force times the sum of the radii is bounded
by a quadratic polynomial in the logarithmic size. -/
structure ForceControl (I : ℝ → ℝ → ℝ → ℝ) (η C : ℝ) : Prop where
  positive : 0 < η
  constant : 0 ≤ C
  measurable : Measurable (fun z : (ℝ × ℝ) × ℝ => I z.1.1 z.1.2 z.2)
  mono : ∀ R r, 0 < R → 0 < r → MonotoneOn (I R r) (Ioc 0 η)
  nonneg : ∀ R r, 0 < R → 0 < r → ∀ β ∈ Ioc 0 η, 0 ≤ I R r β
  upper : ∀ R r, 0 < R → 0 < r → ∀ β ∈ Ioc 0 η,
    (R + r) * I R r β ≤ C * (1 + log (2 + R + r)) ^ 2

variable {S : Finset Site → ℝ} {I : ℝ → ℝ → ℝ → ℝ} {b K U η C : ℝ}

theorem StripEntropy.continuous_disk (h : StripEntropy S b) : Continuous (diskLog S) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((h.diskRemainder_deriv (exp_pos t)).continuousAt.comp continuous_exp.continuousAt)

theorem ForceControl.measurable_profile (hf : ForceControl I η C) (h : StripEntropy S b) :
    Measurable (Function.uncurry (loopProfile S I)) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ => I (exp z.1.1) (exp z.1.2) z.2) :=
    hf.measurable.comp (show Measurable
      (fun z : (ℝ × ℝ) × ℝ => ((exp z.1.1, exp z.1.2), z.2)) by fun_prop)
  have hd := h.continuous_disk.measurable
  change Measurable (fun z : (ℝ × ℝ) × ℝ => loopProfile S I z.1 z.2)
  unfold loopProfile
  exact (((hd.comp measurable_fst.fst).add (hd.comp measurable_fst.snd)).div measurable_const).add
    ((measurable_const.mul ((measurable_exp.comp measurable_fst.fst).add
      (measurable_exp.comp measurable_fst.snd))).mul hm)

theorem ForceControl.monotone (hf : ForceControl I η C) (S : Finset Site → ℝ) (z : ℝ × ℝ) :
    MonotoneOn (loopProfile S I z) (Ioc 0 η) := by
  intro β hβ γ hγ h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hf.mono _ _ (exp_pos _) (exp_pos _) hβ hγ h)
    (mul_pos pi_pos (add_pos (exp_pos _) (exp_pos _))).le)

/-- A common shift in the two labels costs at most its absolute size
in the logarithm of the total diameter. -/
theorem log_size {u v M : ℝ} (hu : u ≤ M) (hv : v ≤ M) (t : ℝ) :
    1 + log (2 + exp (t + u) + exp (t + v)) ≤
      (1 + log (2 + 2 * exp M)) * (1 + |t|) := by
  have he : 2 + exp (t + u) + exp (t + v) ≤ (2 + 2 * exp M) * exp |t| := by
    rw [exp_add, exp_add]
    have ht := exp_le_exp.mpr (le_abs_self t)
    have h₁ := mul_le_mul ht (exp_le_exp.mpr hu) (exp_pos _).le (exp_pos _).le
    have h₂ := mul_le_mul ht (exp_le_exp.mpr hv) (exp_pos _).le (exp_pos _).le
    linarith only [h₁, h₂, one_le_exp_iff.mpr (abs_nonneg t)]
  have hl := log_le_log (by positivity) he
  have hp : 1 ≤ 2 + 2 * exp M := by linarith [exp_pos M]
  rw [log_mul (zero_lt_one.trans_le hp).ne' (exp_pos _).ne', log_exp] at hl
  linarith only [hl, mul_nonneg (log_nonneg hp) (abs_nonneg t)]

/-- Explicit cost for the lattice disk terms, uniform over a bounded
set of physical labels. -/
def diskWeight (S : Finset Site → ℝ) (K U M : ℝ) : ℝ :=
  |U| + SingleWing.intercept S K (exp M) + π * K

theorem diskWeight_nonneg (S : Finset Site → ℝ) {K : ℝ} (hk : 0 ≤ K) (U M : ℝ) :
    0 ≤ diskWeight S K U M := by
  unfold diskWeight SingleWing.intercept
  positivity

theorem LogEstimate.abs_disk (h : LogEstimate S b K U) {u M : ℝ} (hu : u ≤ M) (t : ℝ) :
    |diskLog S (t + u)| ≤ diskWeight S K U M * (1 + |t|) ^ 2 := by
  have hk := mul_nonneg pi_pos.le h.constant
  have hi : 0 ≤ SingleWing.intercept S K (exp M) := by
    unfold SingleWing.intercept
    have := h.constant
    positivity
  have hl := SingleWing.disk_lower h (exp_pos u)
    (by linarith [exp_pos M, exp_le_exp.mpr hu] : exp u ≤ 2 * exp M) t
  rw [log_exp] at hl
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (le_add_of_nonneg_right (abs_nonneg t)) (by norm_num : (2 : ℕ) ≠ 0))
    (diskWeight_nonneg S h.constant U M))
  unfold diskWeight
  have hp := mul_nonneg (abs_nonneg U) (abs_nonneg t)
  have hv := mul_nonneg hi (abs_nonneg t)
  exact abs_le.mpr ⟨by linarith only [hl, hk, hp, hv, abs_nonneg U],
    by linarith only [h.disk (t + u), le_abs_self U, hi, hk, hp, hv, mul_nonneg hk (abs_nonneg t)]⟩

/-- One coefficient for both disk terms and the two-wing force. -/
def profileWeight (S : Finset Site → ℝ) (K U C M : ℝ) : ℝ :=
  diskWeight S K U M + π * C * (1 + log (2 + 2 * exp M)) ^ 2

theorem ForceControl.abs_profile (hf : ForceControl I η C) (h : LogEstimate S b K U)
    {u v M β : ℝ} (hu : u ≤ M) (hv : v ≤ M) (hβ : β ∈ Ioc 0 η) (t : ℝ) :
    |loopProfile S I (t + u, t + v) β| ≤ profileWeight S K U C M * (1 + |t|) ^ 2 := by
  have hr := exp_pos (t + u)
  have hs := exp_pos (t + v)
  have hp := hf.nonneg _ _ hr hs β hβ
  have hm := hf.upper _ _ hr hs β hβ
  have he : 0 ≤ 1 + log (2 + exp (t + u) + exp (t + v)) :=
    add_nonneg zero_le_one (log_nonneg (by linarith))
  have hw := pow_le_pow_left₀ he (log_size hu hv t) 2
  rw [mul_pow] at hw
  simp only [loopProfile, profileWeight, add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact (abs_add_le _ _).trans ((add_le_add (h.abs_disk hu t) (h.abs_disk hv t)).trans_eq (by ring))
  · rw [abs_of_nonneg (mul_nonneg (mul_nonneg pi_pos.le (add_pos hr hs).le) hp), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hm.trans
      (mul_le_mul_of_nonneg_left hw hf.constant)) pi_pos.le).trans_eq (by ring)

end UniqueCFT.Entropy.Sweep
end
