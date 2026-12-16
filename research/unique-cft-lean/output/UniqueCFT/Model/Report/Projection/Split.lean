module

public import UniqueCFT.Model.Report.Projection.Contract
public import UniqueCFT.Lattice.Report.Lift.EncodedDerivative

/-! The measured calibration contracts every instrument direction.
The quotient spectrum therefore yields a full split on the radial
space at every eligible fixed kernel of a sufficiently large step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift.Sound

open Filter MeasureTheory QFTModel.Ising3D UniqueCFT.Report.Radial

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {μ : FieldLaw} {Δ : ℝ} {K : Kernel P.menu.A} {good : ℕ → Prop}

theorem contracts (h : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Fixed P D.slot μ n D.positive Δ K) (hw : w.value^8*(3/4)<1) :
    h.Contracts hf :=
  h.contracts_of_encoded hk hf (h.encoded_deriv hk hf (Projection.ratio_weight w hw))

theorem eventually_split (P : Protocol ν p) (w : Weight)
    (hw : w.value^8*(3/4)<1) :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ {a : P.menu.A} (D : Step P n w a)
      {μ : FieldLaw} {Δ : ℝ} {good : ℕ → Prop}, Sound D μ Δ good →
      ∀ {K : Kernel P.menu.A}, Eligible P D.slot μ K →
        Fixed P D.slot μ n D.positive Δ K → step D μ Δ K =ᵐ[μ.toMeasure] K →
          Nonempty (Scaling.Split (D.evenDerivative (encoded P μ K w a))) := by
  filter_upwards [eventually_spectral P w hw] with n hn
  intro ho a D μ Δ good h K hk hf stable
  exact hn ho D h hk hf stable (h.contracts hk hf hw)

end UniqueCFT.Report.Lift.Sound
end
