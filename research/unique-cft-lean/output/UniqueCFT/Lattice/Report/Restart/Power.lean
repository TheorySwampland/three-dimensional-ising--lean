module

public import UniqueCFT.Lattice.Report.Restart.VarianceChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stability of the reference-normalized second moment.
The dependence on the distance between instruments is linear
and the coefficient can be made arbitrarily small by enlarging
the block ratio. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Response Response.Block Filter
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {D η ε r : ℝ} {W V : Allowed P s}

def strengthSq (W : Allowed P s) (n : ℕ) := W.referenceGain n ^ 2 * W.second n

theorem stable_strength (P : Protocol ν p) (hr : r < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∀ᶠ n in atTop, ∀ {s : ℕ} (W : Allowed P s),
      0 < W.referenceGain n ∧ 1/2 ≤ strengthSq W n ∧ strengthSq W n ≤ 2 := by
  filter_upwards [P.second_concentration hr hf (show 0 < (1:ℝ)/2 by norm_num)] with n h
  intro s W
  obtain ⟨hp,hh⟩ := h s W
  obtain ⟨hu,hv⟩ := abs_le.mp hh
  exact ⟨hp,by unfold strengthSq; linarith only [hu],by unfold strengthSq; linarith only [hv]⟩

theorem strengthSq_eq (W : Allowed P s) (n : ℕ) :
    strengthSq W n = (∫ σ, (signal W n p.test σ)^2 ∂ν.val.toMeasure) +
      ∫ σ, variance W n p.test σ ∂ν.val.toMeasure := by
  rw [strengthSq,← power_second]
  simp_rw [power_eq]
  exact integral_add ((signal_local W n p.test).square.integrable ν.val)
    (variance_integrable W n p.test)

private theorem signed_square (a b k : ℝ) :
    k*(a^2-b^2) ≤ (a-b)^2 + k^2*(a^2+b^2) := by
  linarith only [sq_nonneg (2*(a-b)-k*(a+b)),sq_nonneg (k*(a-b)),sq_nonneg (k*a),
    sq_nonneg (k*b)]

private theorem signal_energy (hw : strengthSq W n ≤ 2) (hv : strengthSq V n ≤ 2)
    (hη : 0 < η) (hd : 0 < D)
    (h : (∫ σ, (signal W n p.test σ - signal V n p.test σ)^2 ∂ν.val.toMeasure) ≤ η^2*D^2) :
    (∫ σ, (signal W n p.test σ)^2 ∂ν.val.toMeasure) -
      (∫ σ, (signal V n p.test σ)^2 ∂ν.val.toMeasure) ≤ 5*η*D := by
  have h₁ := ((signal_local W n p.test).memLp_two ν.val)
  have h₂ := ((signal_local V n p.test).memLp_two ν.val)
  have hi := h₁.integrable_sq
  have hj := h₂.integrable_sq
  have hk := (h₁.sub h₂).integrable_sq
  let k := η*D
  have hu := integral_mono ((hi.sub hj).const_mul k)
    (hk.add ((hi.add hj).const_mul (k^2)))
    (fun σ => signed_square (signal W n p.test σ) (signal V n p.test σ) k)
  rw [integral_const_mul,integral_sub' hi hj,integral_add' hk ((hi.add hj).const_mul (k^2)),
    integral_const_mul,integral_add' hi hj] at hu
  apply le_of_mul_le_mul_left _ (mul_pos hη hd)
  apply hu.trans
  apply (add_le_add h (mul_le_mul_of_nonneg_left (add_le_add
    ((power_signal W n).trans hw) ((power_signal V n).trans hv)) (sq_nonneg k))).trans_eq
  unfold k
  ring

theorem strengthSq_gap (hw : strengthSq W n ≤ 2) (hv : strengthSq V n ≤ 2)
    (hη : 0 < η) (hd : 0 < D)
    (h : (∫ σ, (signal W n p.test σ - signal V n p.test σ)^2 ∂ν.val.toMeasure) ≤ η^2*D^2)
    (hg : (∫ σ, |variance W n p.test σ - variance V n p.test σ| ∂ν.val.toMeasure) ≤ η*D) :
    |strengthSq W n - strengthSq V n| ≤ 6*η*D := by
  have hh := signal_energy hw hv hη hd h
  have hh' := signal_energy hv hw hη hd (by
    simp_rw [sub_sq_comm (signal V n p.test _)]
    exact h)
  have hm : |(∫ σ, variance W n p.test σ ∂ν.val.toMeasure) -
      ∫ σ, variance V n p.test σ ∂ν.val.toMeasure| ≤ η*D := by
    rw [← integral_sub (variance_integrable W n p.test) (variance_integrable V n p.test)]
    exact abs_integral_le_integral_abs.trans hg
  rw [strengthSq_eq,strengthSq_eq]
  exact abs_le.mpr ⟨by linarith only [hh',(abs_le.mp hm).1],
    by linarith only [hh,(abs_le.mp hm).2]⟩

theorem eventually_power (P : Protocol ν p) (hr : r < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {s : ℕ} {W V : Allowed P s} {D : ℝ}, Close W V D → 0 < D →
      |strengthSq W n - strengthSq V n| ≤ ε * D := by
  obtain ⟨B,_,h⟩ := eventually_factor P
  let η := ε/6
  have hη : 0 < η := by unfold η; positivity
  have hu : Tendsto (fun n : ℕ => 4*B^2*(supBound p.test)^2/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [stable_strength P hr hf,h,eventually_signal P p.test (pow_pos hη 2),
    hu.eventually_le_const hη] with n hw hc hs hn
  intro s W V D hclose hd
  have hg := (hc.variance_integral hclose hd p.test).trans (mul_le_mul_of_nonneg_right hn hd.le)
  exact (strengthSq_gap (hw W).2.2 (hw V).2.2 hη hd (hs hclose hd) hg).trans_eq
    (by unfold η; ring)

end UniqueCFT.Report.Restart
end
