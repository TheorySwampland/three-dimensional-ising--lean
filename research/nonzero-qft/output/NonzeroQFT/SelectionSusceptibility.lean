module

public import NonzeroQFT.SelectionMirrorGeometry
public import NonzeroQFT.SelectionMirrorLimit

/-! Integer reflections and positivity control the spin two-point function by a box average. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Coordinate and diagonal reflections of the free Gibbs state compare each
two-point value to the mean of a constant fraction of its displacement box. -/
theorem CriticalState.boxAverageBound (ν : CriticalState) : HasBoxAverageBound ν :=
  ν.siteMirrorComparison.boxAverage

/-- At criticality, nonsummability of the squared two-point function suffices
to select susceptibility records with positive reflected mass. -/
theorem SelectionInput.of_bubble {ν : CriticalState}
    (h : ¬ Summable (fun x : Site => spinCorrelation ν x ^ 2)) : SelectionInput ν :=
  .of_boxAverage_bubble ν.boxAverageBound h

end ConstructiveQFT.Model.Ising3D.ScalingLimit
