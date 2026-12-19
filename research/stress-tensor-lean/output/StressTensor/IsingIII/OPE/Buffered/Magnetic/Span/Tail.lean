module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-! Uniform geometric truncation of a local real-analytic series. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

/-- A single closed ball gives the same geometric decay rate for
every truncation order, including zero. -/
theorem analytic_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : E → ℂ} {p : E} (hk : AnalyticAt ℝ K p) :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∃ P : FormalMultilinearSeries ℝ E ℂ,
      ∀ (n : ℕ) (z : E), ‖z‖ ≤ r → ‖K (p + z) - P.partialSum n z‖ ≤ C * (1 / 256 : ℝ) ^ n := by
  obtain ⟨P,R,hP⟩ := hk
  obtain ⟨s,hs,hsR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.r_pos
  have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hs)
  obtain ⟨a,ha,C,hC,hbound⟩ := hP.uniform_geometric_approx' hsR
  have hq : (0 : ℝ) < 1 / 256 := by norm_num
  refine ⟨C,hC,_,mul_pos hq hs',P,?_⟩
  intro n z hz
  have hin : z ∈ Metric.ball (0 : E) s := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt (mul_lt_of_lt_one_left hs' (by norm_num))
  have hn := div_nonneg (norm_nonneg z) hs'.le
  have hle : a * (‖z‖ / s) ≤ 1 / 256 :=
    (mul_le_of_le_one_left hn ha.2.le).trans ((div_le_iff₀ hs').mpr hz)
  exact (hbound z hin n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha.1.le hn) hle n) hC.le)

end StressTensor.IsingIII.OPE.Buffered.Magnetic
