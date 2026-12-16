module

public import UniqueCFT.Lattice.Report.Restart.Step
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The signed profile is uniformly Lipschitz in relative dilation.
This avoids choosing any bound depending on the eventual marker. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Response Response.Block Filter Set
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {α β : ℝ}

theorem profile_dilation (x : ℝ) (ha : α ∈ Icc (1/2:ℝ) 2) (hb : β ∈ Icc (1/2:ℝ) 2) :
    |profile (α*x) - profile (β*x)| ≤ 4 * |α-β| := by
  have hp : 0 < α := by linarith only [ha.1]
  have hq : 0 < β := by linarith only [hb.1]
  have hx : |x| ≤ 1 + (α*x)^2 := by
    have hh : 2 * |α*x| ≤ 1 + (α*x)^2 := by
      nlinarith only [sq_nonneg (|α*x|-1),sq_abs (α*x)]
    rw [abs_mul,abs_of_pos hp] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right ha.1 (abs_nonneg x)]
  have hy : |1-α*β*x^2| ≤ 4*(1+(β*x)^2) := by
    have ht := mul_le_mul_of_nonneg_right
      (show α ≤ 4*β by linarith only [ha.2,hb.1]) (mul_nonneg hq.le (sq_nonneg x))
    rw [abs_le]
    constructor <;> linarith only [ht,sq_nonneg (β*x),mul_nonneg
      (mul_nonneg hp.le hq.le) (sq_nonneg x)]
  have he : profile (α*x) - profile (β*x) =
      (α-β)*(x*(1-α*β*x^2))/((1+(α*x)^2)*(1+(β*x)^2)) := by
    unfold profile
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (1+(α*x)^2)*(1+(β*x)^2)),
    div_le_iff₀ (by positivity),abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hx hy (abs_nonneg _) (by positivity))
    (abs_nonneg _)).trans_eq (by ring)

theorem transformed_dilation (W : Allowed P s) (n : ℕ) (f : RealTest)
    (ha : α ∈ Icc (1/2:ℝ) 2) (hb : β ∈ Icc (1/2:ℝ) 2) (σ : SpinConfiguration) :
    |transformed W n f α σ - transformed W n f β σ| ≤ 4 * |α-β| := by
  rw [transformed_eq,transformed_eq,← Law.mean_sub]
  apply Law.abs_mean_bound
  intro x
  rw [mul_assoc,mul_assoc]
  exact profile_dilation _ ha hb

theorem Marker.dilation_contract (M : Marker P) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {W V : Allowed P s} {Y Z : Allowed P (s*n)}
      {hn : 0 < n} {D α β : ℝ}, W.Follows Y hn (α * W.referenceGain n) →
      V.Follows Z hn (β * V.referenceGain n) → α ∈ Icc (1/2:ℝ) 2 → β ∈ Icc (1/2:ℝ) 2 →
      Close W V D → 0 < D → |α-β| ≤ (1/16)*D → Close Y Z (D/2) := by
  filter_upwards [eventually_transform P M.test (show 0 < (1:ℝ)/16 by norm_num)] with n ht
  intro s W V Y Z hn D α β hy hz ha hb h hd hα
  rw [Close,M.follows hy,M.follows hz]
  have hp : (∫ σ, (transformed W n M.test α σ - transformed W n M.test β σ)^2
      ∂ν.val.toMeasure) ≤ 1/16 * D^2 := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (integrable_const (μ := ν.val.toMeasure) (1/16 * D^2)) (.of_forall ?_)).trans_eq ?_
    · intro σ
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) ((transformed_dilation W n M.test ha hb σ).trans
        (mul_le_mul_of_nonneg_left hα (by norm_num))) 2).trans_eq (by ring)
    simp
  have hq := ht h hd (show |β| ≤ 2 by
    rw [abs_of_pos (show 0 < β by linarith only [hb.1])]
    exact hb.2)
  have h₁ := (transformed_local W n M.test α).memLp_two ν.val
  have h₂ := (transformed_local W n M.test β).memLp_two ν.val
  have h₃ := (transformed_local V n M.test β).memLp_two ν.val
  have hg := square_add_bound (h₁.sub h₂) (h₂.sub h₃) hp hq
  simp only [Pi.sub_apply,sub_add_sub_cancel] at hg
  exact hg.trans_eq (by ring)

end UniqueCFT.Report.Restart
end
