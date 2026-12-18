module

public import StressTensor.Native.Rational.Limit.Stage
import StressTensor.Local.Outer

/-! Transfer the Fourier values to the odd grids compatible with
a given rational reflection. The sine values vanish already on each
finite grid, independently of the relative width. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Rational.Limit

open Filter QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Native.Fourier
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ} {d : Cut.Stage} {M : ℕ} {l : Values}

theorem ordinary_limit (h : IsMagneticCFTLimit ν z μ W Δ) (hM : d.M = (M : ℝ))
    (hl : d.Moments ν z (Bump.φ 1) l) {q : ℕ} (hq : Odd q) (A : Tensor) (f : UnitTest) :
    Tendsto (ordinary (regrid d hq) ν z A f) atTop (𝓝 (l A false f)) :=
  Local.transfer_moments (e := regrid d hq) h ⟨M, hM⟩ rfl rfl hl A false f

theorem sine_zero (hl : d.Moments ν z (Bump.φ 1) l) (A : Tensor) (f : UnitTest) :
    l A true f = 0 :=
  tendsto_nhds_unique (hl A true f) (tendsto_const_nhds.congr fun n =>
    (Local.sine_cut ν z (Bump.φ 1) A (d.pos n) (d.s n) d.M f.property.1).symm)

end StressTensor.Native.Rational.Limit
end
