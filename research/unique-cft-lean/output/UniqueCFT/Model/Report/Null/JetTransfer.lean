module

public import UniqueCFT.Model.Report.JetMark
public import UniqueCFT.Model.Report.Null.CubeShift
public import UniqueCFT.Model.Report.Null.PhysicalUnit
public import UniqueCFT.Model.Report.Null.EnergyMarker
public import UniqueCFT.Lattice.Report.Arc.Far.Bounds

/-! The degree-three marking of a physical chart. Its one-step
posterior is stationary over the same coefficient algebra. The
scalar projection fixes the measured transfer and kills the
calibration score at every order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Radial (level)
open _root_.UniqueCFT.Report.Radial (Step Weight Space BlockMap JetChart)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {b : Base A}
    {Q : System b ((realMode hμ hcf h hs hk hf hL hr hn 3).scalar A)}
    (m : Marker Q)
    (hl : let _ := localTopology P.menu.A
      ScalarRead (A := A) (E := ↥(localized P.menu.A)) (H := ↥(level hcf.1 3)) m.L)
    (hm : ∀ y, m.L (((realMode hμ hcf h hs hk hf hL hr hn 3).scalar A).U y) = y)
    (G : MenuAction Cube.action P.menu) (ho : Odd n)
    {B : BlockMap P n w a D.slot D.parameter} {q₀ : Space P.menu.A}
    (M : JetChart D B q₀) (q : A ⊗[ℝ] M.E)
    (h₀ : q₀ = encoded P μ K w a)
    (hx : coefficient b.residue.toLinearMap q = M.x)
    (hi : M.rotate.toLinearMap.baseChange A q = q)
    (hσ : LinearMap.range Q.σ = Resampling.extended b w a (M.embedArc q))
    (hR : Q.R = Arc.Posterior.reverse w a (M.embedArc q) (Arc.report b D (M.embedArc q)))
    (he : Resampling.RegularEnergy w a (M.embedArc q))
    (hs' : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w (M.embedArc q))
    (hg : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w (M.embedArc q))
    (hu : Arc.Posterior.CenterLaw w a (M.embedArc q) (M.embedArc q) (Arc.report b D (M.embedArc q)))

include hl hm ho h₀ hx hi hσ hR he hs' hg hu

theorem projected_jet_transfer' (v : A ⊗[ℝ] M.E) :
    let V := levelProject hμ hcf A 3
    let L := M.markChart (V.comp m.L)
    let C := V.comp (m.C.comp (levelInclude hμ hcf A 3))
    L (Arc.taylorMap b q M.R v) =
      (n:A)^3 • C (L (M.rotate.toLinearMap.baseChange A v)) := by
  intro V L C
  have hd : q₀ ∈ D.inputs := h₀.symm ▸ stationary_input hs hk hf
  have hb : Resampling.realPart b (M.embedArc q) ∈ D.inputs :=
    (M.embed_base b q hx).symm ▸ hd
  have S := Arc.Posterior.solved_report D hb he.compatible ho
  have hw := (hu.cell S he he ho).word S
  have hshift := projected_posterior_shift_energy hμ hcf h hs hk hf hL hr hn m hm G ho
    hσ hR he hs' hg S hl
  obtain ⟨hC,hspin,_⟩ := mark_generators_energy hμ hcf h hs hk hf hL hr hn m hm G ho
    hσ hR he hs' hg S
  refine M.mark_transfer b q hx hd he ho hi hw (L := V.comp m.L) (C := C)
    ?_ hshift hspin ?_ ?_ v
  · rw [LinearMap.comp_apply,physical_unit hμ hcf h hs hk hf hL hr hn m.toReadout
      (by norm_num) hR S,map_zero]
  · intro F
    rw [← hR]
    exact m.projected_transfer V (levelInclude hμ hcf A 3) hC F
  intro k F
  have hk' : Resampling.project b w a (M.embedArc q) k F - F ∈ LinearMap.range Q.σ := by
    rw [hσ]
    apply Arc.Far.finite_early (m := k)
    intro j hj
    rw [map_sub,Resampling.project_nested b w a _ he.compatible k j hj,sub_self]
  exact congrArg V (sub_eq_zero.mp
    ((map_sub m.L _ _).symm.trans (m.toReadout.kill_range hk')))

theorem projected_jet_transfer (v : A ⊗[ℝ] M.E)
    (hv : M.rotate.toLinearMap.baseChange A v = v) :
    let V := levelProject hμ hcf A 3
    let L := M.markChart (V.comp m.L)
    let C := V.comp (m.C.comp (levelInclude hμ hcf A 3))
    L (Arc.taylorMap b q M.R v) = (n:A)^3 • C (L v) := by
  simpa only [hv] using projected_jet_transfer' hμ hcf h hs hk hf hL hr hn m hl hm G ho M q
    h₀ hx hi hσ hR he hs' hg hu v

end UniqueCFT.Report.Null
end
