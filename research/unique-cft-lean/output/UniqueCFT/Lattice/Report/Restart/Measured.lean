module

public import UniqueCFT.Lattice.Report.Restart.Gain
public import UniqueCFT.Lattice.Report.Restart.Window
public import UniqueCFT.Lattice.Report.Restart.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Contraction for the exact measured gain, with no common
normalization or matching of slots between the two instruments.
The starting reports may be arbitrary allowed instruments at
the same microscopic width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory QFTModel.Ising3D Response Response.Block Filter
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {r D : ℝ} {W V : Allowed P s} {Y Z : Allowed P (s*n)}

theorem Marker.measured_contract (M : Marker P) (hr : r < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {W V : Allowed P s} {Y Z : Allowed P (s*n)}
      {hn : 0 < n} {D : ℝ}, W.Follows Y hn (W.secondGain n) →
      V.Follows Z hn (V.secondGain n) → Close W V D → 0 < D → Close Y Z (D/2) := by
  have h₀ : P.r < 1/2 := P.width.trans (P.buffer.trans P.inside)
  obtain ⟨B,hB,hw⟩ := eventually_window P h₀ M.interior
  let ε := Real.sqrt (1/(16*B))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε^2 * B = 1/16 := by
    rw [show ε^2 = 1/(16*B) from Real.sq_sqrt (by positivity)]
    field_simp
  filter_upwards [hw,eventually_relative P hr hf he,eventually_transform P M.test
    (show 0 < (1:ℝ)/16 by norm_num)] with n hB' hu ht
  intro s W V Y Z hn D hy hz h hd
  let α := relative W n
  let β := relative V n
  rw [← relative_eq W (hu.1 W).1] at hy
  rw [← relative_eq V (hu.1 V).1] at hz
  rw [Close,M.follows hy,M.follows hz]
  have hp : (∫ σ, (transformed W n M.test α σ - transformed W n M.test β σ)^2
      ∂ν.val.toMeasure) ≤ 1/16 * D^2 := by
    apply (transformed_change W n M.test α β).trans
    apply (mul_le_mul_of_nonneg_left (hB' W) (sq_nonneg _)).trans
    rw [← sq_abs (α-β)]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hu.2 h hd) 2)
      hB.le).trans_eq
    rw [← he']
    ring
  have hq := ht h hd (hu.1 V).2
  have h₁ := (transformed_local W n M.test α).memLp_two ν.val
  have h₂ := (transformed_local W n M.test β).memLp_two ν.val
  have h₃ := (transformed_local V n M.test β).memLp_two ν.val
  have hg := square_add_bound (h₁.sub h₂) (h₂.sub h₃) hp hq
  simp only [Pi.sub_apply,sub_add_sub_cancel] at hg
  exact hg.trans_eq (by ring)

end UniqueCFT.Report.Restart
end
