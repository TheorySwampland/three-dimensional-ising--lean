module

public import UniqueCFT.Model.Report.Projection.Spectrum
public import UniqueCFT.Lattice.Report.Lift.Decay

/-! The actual one-step comparison of calibrated instruments controls
the entire span of their radial derivatives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift.Sound

open MeasureTheory QFTModel.Ising3D UniqueCFT.Report.Radial

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {μ : FieldLaw} {Δ : ℝ} {K : Kernel P.menu.A} {good : ℕ → Prop}

theorem contracts_of_encoded (h : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Fixed P D.slot μ n D.positive Δ K)
    (he : ∀ L : Direction P D.slot, HasDerivAt (fun z => encoded P μ (perturb K L z) w a)
      (Projection.instrument hf w a L) 0) : h.Contracts hf :=
  ⟨fun L => L.amplitude μ,Fintype.card P.menu.A,1/2,
    Nat.cast_nonneg _,by norm_num,by norm_num,
    fun L => L.amplitude_bound μ,fun L => h.amplitude_contract_of_encoded hk hf L (he L)⟩

end UniqueCFT.Report.Lift.Sound
end
