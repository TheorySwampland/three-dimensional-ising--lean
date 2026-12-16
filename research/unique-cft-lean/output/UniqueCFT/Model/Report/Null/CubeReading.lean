module

public import UniqueCFT.Model.Report.Null.SymmetricMark
public import UniqueCFT.Lattice.Report.Arc.CubeEnergy

/-! For a regular symmetric energy, the normalized finite-ring marker
maps invariant input tensors to the symmetric part at each level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Radial (level)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ d : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {Q : System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A)}
    (m : Marker Q)
    (hm : ∀ y, m.L (((realMode hμ hcf h hs hk hf hL hr hn d).scalar A).U y) = y)
    (M : MenuAction Cube.action P.menu) (ho : Odd n)
    {q : A ⊗[ℝ] Space P.menu.A}
    (hσ : LinearMap.range Q.σ = Resampling.extended B w a q)
    (hR : Q.R = Arc.Posterior.reverse w a q (Arc.report B D q))
    (hp : Resampling.RegularEnergy w a q)
    (hs' : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hq : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)
    (S : Arc.Posterior.Solved w a q (Arc.report B D q))

include hm ho hσ hR hp hs' hq S in
theorem mark_reading_energy (V : A ⊗[ℝ] ↥(localized P.menu.A))
    (hV : V = (tableSpin P.menu.flip).baseChange A V)
    (hG : ∀ g, V = (Cube.action.reading M.act g).baseChange A V) :
    levelInclude hμ hcf A d (levelProject hμ hcf A d (m.L V)) = m.L V := by
  refine levelInclude_fixed hμ hcf A (m.L V) ?_ ?_ ?_
  · have ht := S.quotient_spin_energy ho hσ hR hp hs'
    exact ((m.normalized_motion hm ht (realMode_spin hμ hcf h hs hk hf hL hr hn d)).1 V).symm.trans
      (congrArg m.L hV.symm)
  · intro i
    have ht := S.quotient_cube_energy ho hσ hR hp M _ (Cube.axis_square i) (hq _)
    exact ((m.normalized_motion hm ht (M.axis_section hμ hcf h hs hk hf hL hr hn ho i d)).1 V).symm.trans
      (congrArg m.L (hG _).symm)
  intro i j _
  have ht := S.quotient_cube_energy ho hσ hR hp M _ (Cube.exchange_square i j) (hq _)
  exact ((m.normalized_motion hm ht
    (M.exchange_section hμ hcf h hs hk hf hL hr hn ho i j d)).1 V).symm.trans
      (congrArg m.L (hG _).symm)

end UniqueCFT.Report.Null
end
