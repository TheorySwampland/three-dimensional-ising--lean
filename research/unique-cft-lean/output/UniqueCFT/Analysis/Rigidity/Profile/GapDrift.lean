module

public import UniqueCFT.Analysis.Rigidity.Profile.GapPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the collision set one uses the polynomial bound on the two
terms of the drift. Away from collisions the full inverse powers of
the geometric separation are available. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : ℕ} {C : V ≃L[ℝ] V} {f : Grid ι → V} {δ : Gap ι} {c : ℝ}

theorem drift_growth (hb : 2 ≤ b) (C : V ≃L[ℝ] V) {Q : ℕ} {K : ℝ} (hk : 0 ≤ K)
    (hf : ∀ z, ‖f z‖ ≤ K*extent z^Q) :
    ∀ z, ‖drift b C f z‖ ≤ (K*(b:ℝ)^Q+‖C.toContinuousLinearMap‖*K)*extent z^Q := by
  intro z
  have he : extent (b • z) ≤ extent z*(b:ℝ) :=
    extent_of_scale (base_one hb).le _ (realPoint_smul b z)
  rw [drift,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (hf _).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (extent_pos _).le he Q) hk).trans_eq ?_)
    rw [mul_pow]
    ring
  rw [mul_assoc]
  exact (C.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hf z) (norm_nonneg _))

theorem gap_drift (hs : Stable δ c) (hn : ∀ x, 0 ≤ δ.val x) (hb : 2 ≤ b)
    (hd : ∃ Q : ℕ, ∀ p, Control δ Q p (drift b C f))
    (hf : ∃ Q : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖f z‖ ≤ K*extent z^Q) :
    ∃ Q : ℕ, ∀ d : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ z, gapWeight δ c z ^ d * ‖drift b C f z‖ ≤ K*extent z^Q := by
  obtain ⟨A,hA⟩ := hd
  obtain ⟨B,K,hK,hf⟩ := hf
  let L := K*(b:ℝ)^B+‖C.toContinuousLinearMap‖*K
  have hL : 0 ≤ L := by unfold L; positivity
  have hc := hs.1
  refine ⟨max A B,fun d => ?_⟩
  obtain ⟨D,hD,hd⟩ := hA d
  let P := (2+2*c)^d
  have hp : 0 ≤ P := by unfold P; positivity
  refine ⟨P * max D L,by positivity,fun z => ?_⟩
  have he : 1 ≤ extent z := le_add_of_nonneg_right (norm_nonneg (realPoint z))
  have hg := zero_le_one.trans (gap_one hs hn z)
  rw [mul_assoc P]
  rcases le_or_gt 1 (δ.val (realPoint z)) with hz|hz
  · have hh : gapWeight δ c z ≤ (2+2*c)*δ.val (realPoint z) := by
      unfold gapWeight
      linarith only [hz,le_mul_of_one_le_right hc hz]
    have hu := pow_le_pow_left₀ hg hh d
    rw [mul_pow] at hu
    have hv := (le_div_iff₀' (pow_pos (zero_lt_one.trans_le hz) _)).mp (hd z hz)
    refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv.trans
      (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ he (le_max_left _ _))
        (pow_nonneg (extent_pos _).le _) (le_max_of_le_left hD))) hp
  have hh : gapWeight δ c z ≤ 2+2*c := by unfold gapWeight; linarith only [hz]
  exact mul_le_mul (pow_le_pow_left₀ hg hh d) ((drift_growth hb C hK hf z).trans
    (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ he (le_max_right _ _))
      (pow_nonneg (extent_pos _).le _) (le_max_of_le_right hL))) (norm_nonneg _) hp

end UniqueCFT.Rigidity.Profile
end
