module

public import UniqueCFT.Model.Report.Spatial.ArcTriangle
public import UniqueCFT.Model.Report.Spatial.ArcRise
public import UniqueCFT.Model.Report.Spatial.ArcZero
public import UniqueCFT.Model.Report.Spatial.ArcPairing
public import UniqueCFT.Model.Report.Spatial.ArcReciprocity

/-! Joint induction in the jet order, keeping all finite arities
at each stage. Only at the last step is the result specialized to
two points at unit distance and restricted back to the real chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Lift
open _root_.UniqueCFT.Radial (scalarLevel level)
open _root_.UniqueCFT.Rigidity.Arc (RealJet TangentJet)
open scoped Classical TensorProduct RealInnerProductSpace

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Local L.state.K R) (hr : R < 1/2)

theorem all_ward (hu : L.state.PosteriorUnique) (hs : L.WardAscent hμ hcf hL hr) (t : ℕ) :
    L.AllWard hμ hcf hL hr t := by
  induction t with
  | zero => exact L.all_ward_zero hμ hcf hL hr hu
  | succ t ih => exact hs t (L.tangent_ward hμ hcf hL hr hu t ih)

theorem arc_ward_of_ascent (hu : L.state.PosteriorUnique)
    (hs : L.WardAscent hμ hcf hL hr) : L.ArcWard hμ hcf hL hr := by
  intro t z hz hf F ℓ hℓ
  refine ⟨Profile.markedKernel (Fin 2) ℓ F.pairSection F.pairTransfer n,?_,
    (L.all_ward hμ hcf hL hr hu hs t (Fin 2) z hz hf F ℓ hℓ).pair⟩
  exact L.arc_many hμ hcf hL hr (RealJet.base t) z hz F hℓ _
    (Rigidity.Ward.pair_separated Profile.unitPoint_dot)

theorem balance_of_ascent (hu : L.state.PosteriorUnique)
    (hs : L.WardAscent hμ hcf hL hr) : L.ArcBalance hμ hcf hL hr :=
  L.arc_balance_of_ward hμ hcf hL hr hu (L.arc_ward_of_ascent hμ hcf hL hr hu hs)

theorem relative_of_ascent (hu : L.state.PosteriorUnique)
    (hs : L.WardAscent hμ hcf hL hr) :
    ∃ B, B 0 = Rigidity.Arc.centerForm (L.center hμ hcf hL hr) ∧
      Rigidity.Relative B L.germ.drift :=
  L.relative_of_balance hμ hcf hL hr hu (L.balance_of_ascent hμ hcf hL hr hu hs)

theorem relative_of_rise (hu : L.state.PosteriorUnique)
    (hs : L.Rise hμ hcf hL hr) :
    ∃ B, B 0 = Rigidity.Arc.centerForm (L.center hμ hcf hL hr) ∧
      Rigidity.Relative B L.germ.drift :=
  L.relative_of_ascent hμ hcf hL hr hu (L.ward_ascent_of_rise hμ hcf hL hr hs)

end UniqueCFT.Report.Radial.CubeChart
end
