module

public import UniqueCFT.Lattice.Report.Lift.Invariant
public import UniqueCFT.Lattice.Report.Lift.Moving
public import UniqueCFT.Lattice.Report.Lift.EncodedDerivative
public import UniqueCFT.Lattice.Report.Lift.SlopeIntegral
public import UniqueCFT.Lattice.Report.Insertion.Instrument
import Mathlib.Tactic.Linarith

/-! Physical contraction of all admissible instrument directions.
The gain derivative is the derivative at the kernel's own state,
including its variation when the letter probabilities change. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {Δ β : ℝ} {good : ℕ → Prop} {K : Kernel P.menu.A}

namespace Sound

variable (h : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hK : Fixed P D.slot μ n D.positive Δ K) (L : Direction P D.slot)

include hk in
set_option maxHeartbeats 650000 in
theorem amplitude_response
    (hg : HasDerivAt (fun z => setting D μ (perturb K L z)) β 0) :
    (responseDirection hK h.interior L (setting D μ K) β).amplitude μ ≤
      (1/2) * L.amplitude μ := by
  rw [one_div,inv_mul_eq_div]
  apply Direction.amplitude_le (responseDirection hK h.interior L (setting D μ K) β) (div_nonneg (L.amplitude_nonneg μ) zero_le_two)
  intro o
  let F (z : ℝ) (X : TemperedField) :=
    (step D μ Δ (perturb K L z) X).mean (axis P o)
  obtain ⟨r,_,_,hu⟩ := h.supported
  have hm : ∀ᶠ z in 𝓝 (0:ℝ), Measurable (F z) := by
    filter_upwards [hk.perturb hK.lower L] with z hz
    exact Finset.measurable_sum _ fun b _ => ((hu hz).measurable b).mul_const _
  obtain ⟨_,_,hb⟩ := (responseDirection hK h.interior L (setting D μ K) β).along_bounded o
  refine slope_integral_bound (fun X => response_along L hK.lower hg hK h.interior o X)
    hm (fun _ _ => Law.abs_mean_bound _ (axis_le P o)) hb ?_
  filter_upwards [hK.lower.small P.menu.pos L,hk.perturb hK.lower L] with z hz he
  simp only [perturb_zero]
  exact (h.contract he hk (hz.within L μ)
    (mul_nonneg (abs_nonneg _) (L.amplitude_nonneg μ))).axis o

include hk in
theorem amplitude_contract_of_deriv
    (hg : HasDerivAt (fun z => setting D μ (perturb K L z))
      (fderiv ℝ D.gain (encoded P μ K w a) (Projection.instrument hK w a L)) 0) :
    (calibratedDirection D (encoded P μ K w a) hK h.interior L).amplitude μ ≤
      (1/2) * L.amplitude μ :=
  h.amplitude_response hk hK L hg

include hk in
theorem amplitude_contract_of_encoded
    (he : HasDerivAt (fun z => encoded P μ (perturb K L z) w a)
      (Projection.instrument hK w a L) 0) :
    (calibratedDirection D (encoded P μ K w a) hK h.interior L).amplitude μ ≤
      (1/2) * L.amplitude μ := by
  apply h.amplitude_contract_of_deriv hk hK L
  simpa only [perturb_zero,Function.comp_def,setting] using!
    (D.analytic _).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 he

include hk in
theorem amplitude_contract (hw : w.value^2 * Projection.ratio < 1) (L : Direction P D.slot) :
    (calibratedDirection D (encoded P μ K w a) hK h.interior L).amplitude μ ≤
      (1/2) * L.amplitude μ :=
  h.amplitude_contract_of_encoded hk hK L (h.encoded_deriv hk hK hw L)

end Sound
end UniqueCFT.Report.Lift
end
