module

public import UniqueCFT.Model.Report.Null.RealMode
public import UniqueCFT.Lattice.Report.Arc.PosteriorUnit
public import UniqueCFT.Lattice.Report.Null.Scalar

/-! At any positive energy the stationary physical posterior
annihilates the unit after the marked readout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct


variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]

variable [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n) {d : ℝ}
    {Q : System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A)}

theorem physical_unit (m : Readout Q) (hd : 0 < d)
    (hR : Q.R = Arc.Posterior.reverse w a q T)
    (hu : Arc.Posterior.Solved w a q T) : m.L (Arc.unit A P.menu.A) = 0 := by
  refine Arc.readout_unit m ?_ (hR.symm ▸ hu.reverse_unit)
  change IsUnit (1-algebraMap ℝ A (realMode hμ hcf h hs hk hf hL hr hn d).value)
  rw [realMode_value]
  have hh : Real.exp (-Real.log (n:ℝ) * d) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
      (neg_neg_of_pos (Real.log_pos (by exact_mod_cast hn : 1 < (n:ℝ)))) hd)
  simpa only [map_one] using unit_gap (A := A) hh.ne'

end UniqueCFT.Report.Null
end
