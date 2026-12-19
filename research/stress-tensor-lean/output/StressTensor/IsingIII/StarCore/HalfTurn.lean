module

public import StressTensor.IsingIII.StarCore.Wedge
public import StressTensor.IsingIII.StarCore.Standard
public import StressTensor.IsingIII.QuarterTurn.Transport

/-! The geometric half turn and the two Tomita graphs. The spectral
exponential is the same closed operator used for the quarter turn.
The converse at the upper edge uses closedness of the Tomita graph. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open Filter UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ComplexConjugate InnerProductSpace
open UniqueCFT.Modular (standard polar polar_twice low_tendsto)
open UniqueCFT.Modular.Bisognano (wedge_reflection)
open UniqueCFT.Modular.Inclusion (smooth smooth_real smooth_graph top_point)
open UniqueCFT.Modular.Logarithm (power_tendsto power_top)

/-- The imaginary boundary recovers the exact graph, including its domain. -/
theorem tomita_iff_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {S : StandardSubspace E} {x y : E} :
    Modular.Graph S x y ↔
      Tendsto (fun n => smooth S n ((Real.pi : ℂ) * Complex.I) x)
        atTop (𝓝 (polar S y)) := by
  constructor
  · intro hg
    have ht := power_tendsto hg (top_point 0)
    rw [power_top hg, Modular.motion_zero, Complex.ofReal_zero, zero_add] at ht
    exact ht
  · intro ht
    have hy := (polar S).continuous.continuousAt.tendsto.comp ht
    rw [polar_twice] at hy
    refine (Modular.Graph.closed S).mem_of_tendsto
      ((low_tendsto S x).prodMk_nhds hy) (Eventually.of_forall fun n => ?_)
    have hg := smooth_graph S n 0 x
    rw [smooth_real, Modular.motion_zero, Complex.ofReal_zero, zero_add] at hg
    exact hg

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
variable (h : IsMagneticCFTLimit ν z μ R Δ) {x y : GNS.space R}

include h

private theorem polar_right (hs : QuarterTurn.Standard R) (v : GNS.space R) :
    polar (standard hs.1 hs.2) v = reflectionMap R v :=
  DFunLike.congr_fun (wedge_reflection (Wick.actualPair h.2.1.reconstruction)
    (RealTime.Unit.wedge_duality h).symm.le) v

/-- In physical rapidity the right wedge uses exp(-πB). -/
theorem wedge_tomita_iff (hs : QuarterTurn.Standard R) :
    Modular.Graph (standard hs.1 hs.2) x y ↔ QuarterTurn.Graph R Real.pi x (reflectionMap R y) := by
  rw [tomita_iff_top, polar_right h hs]
  exact ⟨fun ht => ⟨hs, ht⟩, fun hg => hg.tendsto hs⟩

/-- The adjoint uses exp(+πB) and the same reflection. -/
theorem wedge_adjoint_iff (hs : QuarterTurn.Standard R) :
    Modular.Graph (standard hs.1 hs.2).symplComp x y ↔
      QuarterTurn.Graph R (-Real.pi) x (reflectionMap R y) := by
  let S := standard hs.1 hs.2
  constructor
  · intro hg
    have hk := hg.swap.polar_pair
    rw [StandardSubspace.symplComp_symplComp_eq, Modular.polar_complement,
      Modular.polar_complement, polar_right h hs, polar_right h hs] at hk
    have he := (wedge_tomita_iff h hs).mp hk
    rw [reflectionMap_twice] at he
    exact he.reverse
  · intro he
    have ht := he.reverse
    rw [neg_neg] at ht
    have hk : Modular.Graph S (reflectionMap R y) (reflectionMap R x) :=
      (wedge_tomita_iff h hs).mpr (by rwa [reflectionMap_twice])
    have hg := hk.polar_pair.swap
    rw [show S = standard hs.1 hs.2 from rfl, polar_right h hs, polar_right h hs,
      reflectionMap_twice, reflectionMap_twice] at hg
    exact hg

/-- Magnetic word pairs form a core for the actual spectral half turn. -/
theorem wedge_pair_iff :
    (x,y) ∈ (pairSpan R DoubleCone.wedge).topologicalClosure ↔
      QuarterTurn.Graph R Real.pi x (reflectionMap R y) := by
  have hs : Modular.Inclusion.StandardAt (Edge.localAlg R DoubleCone.wedge) (GNS.vacuum R) := by
    rw [wedge_alg]
    exact QuarterTurn.standard_right h
  rw [(wedge_core h).graph_iff hs]
  revert hs
  rw [wedge_alg]
  exact fun hs => wedge_tomita_iff h hs

end StressTensor.IsingIII.StarCore
end
