module

public import UniqueCFT.Lattice.Report.Arc.CoordinateTensor
public import UniqueCFT.Lattice.Report.Arc.FiniteBase
public import UniqueCFT.Analysis.Rigidity.Approx.TaylorReading
public import UniqueCFT.Analysis.Rigidity.Slice

/-! A center point over the local quotient by the coordinates of the
drift. Its residue is zero and its drift vanishes identically, before
any choice of a one-parameter deformation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open MvPowerSeries Report.Null
open scoped TensorProduct

variable {E σ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype σ] [DecidableEq σ] (e : E ≃L[ℝ] (σ → ℝ)) (f : E → E) (N : ℕ)

def equationSeries (i : σ) :=
  Approx.taylor (Approx.series (Report.Arc.coordinateFunction e f i))

abbrev EquationAlgebra := QuotientRing σ (equationSeries e f) N

theorem equation_origin (hf : f 0 = 0) (i : σ) :
    constantCoeff (equationSeries e f i) = 0 :=
  (Approx.constantCoeff_taylor_series _).trans (Report.Arc.coordinate_origin e f hf i)

def equationBase (hf : f 0 = 0) : Base (EquationAlgebra e f N) :=
  QuotientRing.base _ N (equation_origin e f hf)

def variableAt (i : σ) : EquationAlgebra e f N := QuotientRing.read _ N (X i)

def equationPoint : EquationAlgebra e f N ⊗[ℝ] E :=
  Report.Arc.coordinateTensor e (variableAt e f N)

theorem variable_residue (hf : f 0 = 0) (i : σ) :
    (equationBase e f N hf).residue (variableAt e f N i) = 0 := by
  rw [equationBase,variableAt,QuotientRing.base_read,constantCoeff_X]

theorem equation_residue (hf : f 0 = 0) :
    coefficient (equationBase e f N hf).residue.toLinearMap (equationPoint e f N) = 0 :=
  Report.Arc.coordinate_residue _ e _ (variable_residue e f N hf)

theorem equation_taylor (hf : f 0 = 0) {g : (σ → ℝ) → ℝ} (hg : AnalyticAt ℝ g 0) :
    Report.Arc.taylor (equationBase e f N hf)
      (Report.Arc.originTensor (variableAt e f N)) g =
      QuotientRing.read (equationSeries e f) N (Approx.taylor (Approx.series g)) := by
  have h₀ := Report.Arc.origin_residue _ _ (variable_residue e f N hf)
  rw [Approx.taylor_series_read _ (QuotientRing.read_tail _ N)]
  exact Report.Arc.Jet.taylor_word (variableAt e f N) (fun i => Pi.single i 1)
    _ _ h₀ rfl hg

theorem equation_solve [CompleteSpace E] (hf : f 0 = 0) (ha : AnalyticAt ℝ f 0) :
    Report.Arc.taylorValue (equationBase e f N hf) (equationPoint e f N) f = 0 := by
  apply Report.Arc.coordinate_vanishes _ _ _ (variable_residue e f N hf) ha
  intro i
  rw [equation_taylor e f N hf (Report.Arc.coordinate_analytic e ha i)]
  exact QuotientRing.read_kill (equationSeries e f) N i

variable [CompleteSpace E] {T : E → E} {q : E} (M : Germ T q)
    (c : M.Base ≃L[ℝ] (σ → ℝ))

theorem center_residue :
    coefficient (equationBase c M.drift N M.drift_zero).residue.toLinearMap
      (equationPoint c M.drift N) = 0 :=
  equation_residue c M.drift N M.drift_zero

theorem center_drift (hT : AnalyticAt ℝ T q) :
    Report.Arc.taylorValue (equationBase c M.drift N M.drift_zero)
      (equationPoint c M.drift N) M.drift = 0 := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  have : CompleteSpace M.Base := FiniteDimensional.completeSpace ℝ _
  exact equation_solve c M.drift N M.drift_zero (M.analytic_drift hT)

end UniqueCFT.Rigidity.Arc
end
