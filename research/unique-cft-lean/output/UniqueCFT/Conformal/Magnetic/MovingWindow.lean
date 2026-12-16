module

public import UniqueCFT.Conformal.Magnetic.HeatAction
public import UniqueCFT.Conformal.Magnetic.HeatStandard

/-! A time window whose spatial input also varies. At each strictly
positive heat time, both the window and its time generator converge.
The heat is applied before using the shrinking-window bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter MeasureTheory GNS.Spectrum Diamond.Domain
open Diamond.Domain.Magnetic.Plane (Profile standardVector standardVector_limit
  standardVector_energy_limit heatPoint)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : OneParameterUnitaryGroup E) {f : ℝ → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (hi : ∫ t, f t = 1)

include hf hc hi in
theorem moving_window {v : ℝ → E} {x : E} (hv : Tendsto v (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun h => window U f h (v h)) (𝓝[>] 0) (𝓝 x) := by
  have hz : Tendsto (fun h => window U f h (v h - x)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul (∫ s, |f s|)
    rw [mul_zero] at ht
    exact squeeze_zero (fun _ => norm_nonneg _) (fun h => norm_window U f h _) ht
  have hh := hz.add (window_tendsto U hf hc hi x)
  rw [zero_add] at hh
  refine hh.congr fun h => ?_
  simp only [← smearing_apply U hf hc, map_sub, sub_add_cancel]

include hf hc in
theorem heat_time_window (S : Heat U) {r : ℝ} (hr : 0 ≤ r) (h : ℝ) (x : E) :
    S.T r (window U f h x) = window U f h (S.T r x) := by
  unfold window
  rw [← (S.T r).integral_comp_comm (integrable_window U hf hc h x)]
  simp only [map_smul, S.commute r hr]

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R) {r : ℝ}

def timeVector (f : ℝ → ℝ) (h : ℝ) :=
  window (GNS.timeGroup R Diamond.time) f h (standardVector P hμ hK hR h)

include hf hc hi

theorem timeVector_limit (hr : 0 < r) :
    Tendsto (fun h => (timeHeat R).T r (timeVector P hμ hK hR f h))
      (𝓝[>] 0) (𝓝 (heatPoint P hμ hK hR r)) := by
  simp only [timeVector, heat_time_window _ hf hc _ hr.le]
  exact moving_window _ hf hc hi (standardVector_limit P hμ hK hR hr)

theorem timeVector_energy_limit (hr : 0 < r) :
    Tendsto (fun h => energy (GNS.timeGroup R Diamond.time)
      ((timeHeat R).T r (timeVector P hμ hK hR f h))) (𝓝[>] 0)
      (𝓝 (energy (GNS.timeGroup R Diamond.time) (heatPoint P hμ hK hR r))) := by
  refine (moving_window (GNS.timeGroup R Diamond.time) hf hc hi
    (standardVector_energy_limit P hμ hK hR hr Diamond.time)).congr fun h => ?_
  rw [timeVector, heat_time_window _ hf hc _ hr.le,
    energy_smearing _ hf hc _ (timeHeat_mem R Diamond.time hr _)]

end UniqueCFT.Magnetic
end
