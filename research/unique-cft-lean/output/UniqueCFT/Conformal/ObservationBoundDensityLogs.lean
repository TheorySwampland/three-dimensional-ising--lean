module

public import UniqueCFT.Conformal.ObservationBoundChartJoint
public import UniqueCFT.Conformal.ObservationBoundDensityModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Actual masked log likelihoods on the joint finite-dimensional
report. Only the parameter labels used in the table are prescribed.
Repeated labels in a chart have exactly the same signal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D Tiling

/-- A finite parameter table, extended by zero off its prescribed labels. -/
def lookupParameter {ι Y : Type*} [Zero Y] (label : ι → Point 2) (f : ι → Y) (a : Point 2) : Y := by
  classical
  exact if h : ∃ j, label j = a then f h.choose else 0

private theorem lookupParameter_apply {ι Y : Type*} [Zero Y] (label : ι → Point 2) (f : ι → Y)
    (he : ∀ j k, label j = label k → f j = f k) (j : ι) :
    lookupParameter label f (label j) = f j := by
  have h : ∃ k, label k = label j := ⟨j, rfl⟩
  rw [lookupParameter, dite_eq_left h]
  exact he _ _ h.choose_spec

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}

namespace Report

variable (e : G.Report)

/-- The signal and two-noise switch on a physical set. Every relevant
set is a stable mask. -/
def inputOn (n : ℕ) (A : Set Space) (x : e.Sample n) : (e.family n).span := by
  classical
  exact if hm : StableMask (e.family n).span A then hm.select (e.observation n 0 x) x.2.2 else 0

theorem inputOn_region (n : ℕ) (S : Finset G.CellIndex) (x : e.Sample n) :
    e.inputOn n ((gridMask G.N G.M G.K).region S) x = e.maskedInput n S 0 x := by
  rw [inputOn, dite_eq_left (e.stable n S)]
  rfl

private theorem time_label_injective (s : Scale) :
    Function.Injective (fun j => timeParameter (signedStep s.h j)) := by
  intro i j he
  have h : signedStep s.h i = signedStep s.h j := by
    simpa [timeParameter] using congrFun he 0
  have hh := s.hh
  fin_cases i <;> fin_cases j <;> simp [signedStep] at h ⊢ <;> linarith

def fullLog (n : ℕ) (A : Set Space) (a : Point 2) : e.Sample n → ℝ :=
  lookupParameter (fun j => timeParameter (signedStep s.h j))
    (fun j x => Real.log (e.density n j (e.inputOn n A x))) a

theorem fullLog_apply (n : ℕ) (S : Finset G.CellIndex) (j : Fin 3) :
    e.fullLog n ((gridMask G.N G.M G.K).region S) (timeParameter (signedStep s.h j)) =
      fun x => Real.log (e.density n j (e.maskedInput n S 0 x)) := by
  unfold fullLog
  simp only [e.inputOn_region]
  exact lookupParameter_apply _ _ (fun i k hik => congrArg _ (time_label_injective s hik)) j

end Report

namespace ChartBounds

variable (hg : G.ChartBounds) {J : Type} [Finite J]
    (F : SpatialFamily (volume : Measure (Point 2)) J)

theorem localDensity_congr (n : ℕ) (c : G.CellIndex) {j k : Fin 5}
    (he : G.chartWidth c • G.chartParameter c j = G.chartWidth c • G.chartParameter c k) :
    hg.localDensity n c j = hg.localDensity n c k := by
  have hp := smul_right_injective (Point 2) (G.chartWidth_pos c).ne' he
  rw [localDensity, localDensity, localSignal, localSignal, hg.localSite_congr n c hp]

def localLog (n : ℕ) (c : G.CellIndex) (A : Set Space) (a : Point 2) :
    (hg.jointReport F).Sample n → ℝ :=
  lookupParameter (fun j => G.chartWidth c • G.chartParameter c j)
    (fun j x => Real.log (hg.localDensity n c j
      (hg.localReadout F n c ((hg.jointReport F).inputOn n A x)))) a

theorem localLog_apply (n : ℕ) (c : G.CellIndex) (S : Finset G.CellIndex) (j : Fin 5) :
    hg.localLog F n c ((gridMask G.N G.M G.K).region S) (G.chartWidth c • G.chartParameter c j) =
      fun x => Real.log (hg.localDensity n c j
        (hg.localReadout F n c ((hg.jointReport F).maskedInput n S 0 x))) := by
  unfold localLog
  simp only [Report.inputOn_region]
  apply lookupParameter_apply
  intro i k hik
  rw [hg.localDensity_congr n c hik]

/-- All likelihoods in the finite observation table. The arbitrary
off-grid values are unused, and the finite labels admit interpolation. -/
def logs : (hg.jointReport F).Logs := by
  classical
  exact fun n => ⟨(hg.jointReport F).fullLog n,
    fun z => if hz : z ∈ grid G.N G.K then hg.localLog F n ⟨z, hz⟩ else 0⟩

theorem exactMaskModel : (hg.jointReport F).ExactMaskModel (hg.logs F) :=
  fun j S n => (hg.jointReport F).fullLog_apply n S j

theorem logs_chart (n : ℕ) (c : G.CellIndex) (S : Finset G.CellIndex) (j : Fin 5) :
    (hg.logs F n).chart c ((gridMask G.N G.M G.K).region S) (G.chartWidth c • G.chartParameter c j) =
      fun x => Real.log (hg.localDensity n c j
        (hg.localReadout F n c ((hg.jointReport F).maskedInput n S 0 x))) := by
  simp only [logs, dite_eq_left c.property]
  exact hg.localLog_apply F n c S j

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
