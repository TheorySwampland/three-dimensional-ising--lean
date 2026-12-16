module

public import UniqueCFT.Analysis.Modular.Calculus

/-! Bounded approximants to (log C - log (1-C))/(2π). Each approximant
agrees with every later one on the support of its low-frequency window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open scoped Real

def clip (n : ℕ) (s : ℝ) : ℝ := max (threshold n) (min s (1 - threshold n))

def frequency (n : ℕ) (s : ℝ) : ℝ :=
  (Real.log (clip n s) - Real.log (clip n (1 - s))) / (2 * π)

theorem clip_mem (n : ℕ) (s : ℝ) : clip n s ∈ Set.Icc (threshold n) (1 - threshold n) :=
  ⟨le_max_left _ _, max_le (by linarith [threshold_le n]) (min_le_right _ _)⟩

theorem clip_pos (n : ℕ) (s : ℝ) : 0 < clip n s := (threshold_pos n).trans_le (clip_mem n s).1

@[fun_prop] theorem clip_continuous (n : ℕ) : Continuous (clip n) := by unfold clip; fun_prop

@[fun_prop] theorem frequency_continuous (n : ℕ) : Continuous (frequency n) := by
  have hc := (clip_continuous n).log fun s => (clip_pos n s).ne'
  exact (hc.sub (hc.comp (continuous_const.sub continuous_id))).div_const _

theorem log_threshold (n : ℕ) :
    Real.log (1 - threshold n) - Real.log (threshold n) = level n * (2 * π) := by
  have hq : 0 < 1 - threshold n := by linarith [threshold_le n]
  rw [← Real.log_div hq.ne' (threshold_pos _).ne',
    show (1 - threshold n) / threshold n = (decay n ^ 2)⁻¹ by
      have hp := decay_pos n
      unfold threshold
      field_simp
      ring, Real.log_inv, Real.log_pow, decay, Real.log_exp]
  push_cast
  ring

theorem frequency_norm (n : ℕ) (s : ℝ) : ‖frequency n s‖ ≤ level n := by
  have lo (u) := Real.log_le_log (threshold_pos n) (clip_mem n u).1
  have hi (u) := Real.log_le_log (clip_pos n u) (clip_mem n u).2
  rw [frequency, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * π),
    div_le_iff₀ (by positivity), ← log_threshold]
  exact abs_sub_le_iff.mpr ⟨sub_le_sub (hi _) (lo _), sub_le_sub (hi _) (lo _)⟩

theorem threshold_antitone : Antitone threshold := by
  exact antitone_nat_of_succ_le fun n => by linarith [threshold_next n, threshold_pos (n+1)]

theorem frequency_agree {m n : ℕ} (hm : n ≤ m) (s : ℝ) :
    frequency m s * middle n s = frequency n s * middle n s := by
  by_cases h : middle n s = 0
  · rw [h, mul_zero, mul_zero]
  obtain ⟨h₁, h₂⟩ := middle_support h
  have he (k) (hk : n ≤ k) : clip k s = s ∧ clip k (1-s) = 1-s := by
    have ht := threshold_antitone hk
    constructor <;> rw [clip, min_eq_left (by linarith), max_eq_right (by linarith)]
  rw [frequency, frequency, (he m hm).1, (he m hm).2, (he n le_rfl).1, (he n le_rfl).2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E)

/-- The clamped generator as a bounded complex-linear operator. -/
def generator (n : ℕ) : E →L[ℂ] E := cfc (frequency n) (transform S)

theorem generator_selfAdjoint (n : ℕ) : IsSelfAdjoint (generator S n) :=
  (cfc_star (frequency n) _).symm

theorem generator_bound (n : ℕ) : ‖generator S n‖ ≤ level n :=
  norm_cfc_le (level_pos n).le (fun s _ => frequency_norm n s)

theorem generator_low {m n : ℕ} (hm : n ≤ m) :
    generator S m * low S n = generator S n * low S n := by
  simp only [generator, low]
  rw [← cfc_mul _ _ _ (frequency_continuous m).continuousOn (middle_continuous n).continuousOn,
    ← cfc_mul _ _ _ (frequency_continuous n).continuousOn (middle_continuous n).continuousOn]
  exact cfc_congr fun s _ => frequency_agree hm s

theorem generator_commute (m n : ℕ) : Commute (generator S m) (low S n) := by
  unfold Commute SemiconjBy generator low
  rw [← cfc_mul _ _ _ (frequency_continuous m).continuousOn (middle_continuous n).continuousOn,
    ← cfc_mul _ _ _ (middle_continuous n).continuousOn (frequency_continuous m).continuousOn]
  exact cfc_congr fun _ _ => mul_comm _ _

end UniqueCFT.Modular
end
