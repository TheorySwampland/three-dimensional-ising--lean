module

public import StressTensor.Unit.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Recovering real-shell retention from a varying normalization.
The magnitude of the continuum stress prediction is measured by an
actual separated pair, at an arbitrarily small positive shell radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit.Channel

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Mirror
open scoped Topology RealInnerProductSpace

variable (j : Channel) {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {p : NormalizationTest} {μ : FieldLaw} {D : Joint.ShellData μ}
    {L : ℝ → ℝ × ℝ} {K : MixedKernel} {y : Point 2} {b α : ℝ}

theorem pair_inner (hr : Joint.Represents D K) (hy : y ≠ 0) (hb : 0 < b) :
    ∃ ρ > 0, ρ + ρ < b ∧ j.pair K y =
      ⟪D.stress 0 ρ j.polarization, D.stress y ρ j.polarization⟫ := by
  have hs := separated_pair hy
  have hi := Sum.elim_injective.mpr (separated_iff.mp hs)
  obtain ⟨ρ, ⟨hρ, ht⟩, ha⟩ := ((show ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ ∧ ρ < b/2
    from Ioo_mem_nhdsGT (half_pos hb)).and (Joint.eventually_apart hi)).exists
  refine ⟨ρ, hρ, by linarith only [ht], ?_⟩
  rw [pair, hr _ _ _ _ hs _ ρ hρ ha, Joint.ShellData.moment, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  simp only [Fin.prod_univ_two, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.inner_apply, mul_one]

theorem pairLaw_of_inner (hr : Joint.Represents D K) (hy : y ≠ 0)
    {C : ℝ} (hc : C ≠ 0)
    (he : ∀ b ρ : ℝ, 0 < b → 0 < ρ → ρ + ρ < b →
      ⟪D.stress 0 ρ j.polarization, D.stress (b • y) ρ j.polarization⟫ =
        C / b ^ 6) :
    j.PairLaw K := by
  have h (b : ℝ) (hb : 0 < b) : j.pair K (b • y) = C / b ^ 6 := by
    obtain ⟨ρ, hρ, ht, hi⟩ := j.pair_inner hr (smul_ne_zero hb.ne' hy) hb
    exact hi.trans (he b ρ hb hρ ht)
  have h1 := h 1 zero_lt_one
  rw [one_smul, one_pow, div_one] at h1
  refine ⟨y, hy, h1.trans_ne hc, fun b hb => ?_⟩
  rw [h1, h b hb, mul_div_cancel₀ _ (pow_ne_zero _ hb.ne')]

theorem pair_scale (hs : Joint.Strong ν p μ z L D) (hf : IsFullScalingLimit ν p μ)
    (hr : Joint.Represents D K) (hp : j.PairLaw K) (hb : 0 < b) :
    b^3 * ‖D.stress 0 b j.polarization‖ = ‖D.stress 0 1 j.polarization‖ := by
  obtain ⟨y, hy, hk, hd⟩ := hp
  have hm : MovingScaleLimit ν z L K := by
    intro k m x y hxy A u v hu hv
    obtain ⟨ρ, hρ, ha⟩ := Joint.apart_mixed hxy
    rw [hr _ _ _ _ hxy _ ρ hρ ha]
    exact hs.moving hf hρ ha A hu hv
  have ht : Tendsto (fun R : ℝ => b * R) atTop atTop := tendsto_id.const_mul_atTop hb
  have hl := j.slow_of_pair hm hy hk hb (hd b hb)
  have ha := ((j.forecast_limit hs hf zero_lt_one).comp ht).mul hl
  rw [mul_one] at ha
  apply tendsto_nhds_unique ((j.forecast_limit hs hf hb).const_mul (b ^ 3))
  refine ha.congr' ?_
  filter_upwards [ht.eventually (j.unit_ne hm hy hk)] with R hu
  rw [Function.comp_apply, one_mul, div_mul_div_comm, mul_comm |j.amount (L (b * R))| _,
    mul_div_mul_right _ _ (abs_ne_zero.mpr hu),
    mul_pow, mul_assoc (b ^ 3), mul_div_assoc]

theorem pair_positive (hs : Joint.Strong ν p μ z L D) (hf : IsFullScalingLimit ν p μ)
    (hr : Joint.Represents D K) (hp : j.PairLaw K) :
    0 < ‖D.stress 0 1 j.polarization‖ := by
  obtain ⟨y, hy, hk, hd⟩ := hp
  obtain ⟨ρ, hρ, _, he⟩ := j.pair_inner hr hy zero_lt_one
  rw [← j.pair_scale hs hf hr ⟨y,hy,hk,hd⟩ hρ]
  refine mul_pos (pow_pos hρ _) (norm_pos_iff.mpr fun hz => hk ?_)
  rw [he, hz, inner_zero_left]

/-- In particular, every sufficiently large real shell retains a fraction
α of the raw observable, for any α strictly below the canonical ratio. -/
theorem pair_retained (hs : Joint.Strong ν p μ z L D) (hf : IsFullScalingLimit ν p μ)
    (hr : Joint.Represents D K) (hp : j.PairLaw K) (hb : 0 < b)
    (hα : α < 1 / b ^ 3) :
    ∀ᶠ R : ℝ in atTop, 0 < ‖forecast ν j.support R‖ ∧
      α * ‖forecast ν j.support R‖ ≤ ‖forecast ν j.support (b * R)‖ := by
  have h1 := j.pair_positive hs hf hr hp
  apply j.forecast_retention hs hf hb h1
  refine (mul_lt_mul_of_pos_right hα h1).trans_eq ?_
  rw [← j.pair_scale hs hf hr hp hb, one_div, inv_mul_cancel_left₀ (pow_ne_zero _ hb.ne')]

end StressTensor.Unit.Channel
end
