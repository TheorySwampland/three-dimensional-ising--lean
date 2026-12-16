module

public import UniqueCFT.Model.Report.Profile.FrameGenerators
public import UniqueCFT.Model.Report.Profile.FrameTransfer
public import UniqueCFT.Model.Report.Null.ArcInclusion

/-! At the selected physical level the normalized marker intertwines
all generating symmetries. Its transfer commutes with the same action
in finite real coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile.Frame

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null Spatial
open _root_.UniqueCFT.Radial (level)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical TensorProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (M : MenuAction Cube.action P.menu)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hact : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)

include hq hc ho hspin hact

theorem family_motion (d : ℝ) (g : Generator) :
    (∀ x, (F.marker d).L ((label M g).reading.baseChange A x) =
      (levelAction hμ hcf d g).baseChange A ((F.marker d).L x)) ∧
    ∀ y, (F.marker d).C ((levelAction hμ hcf d g).baseChange A y) =
      (levelAction hμ hcf d g).baseChange A ((F.marker d).C y) := by
  have hi : Resampling.realPart B q ∈ D.inputs := hq.symm ▸ stationary_input hs hk hf
  have S := Arc.Posterior.solved_report D hi hc.compatible ho
  cases g with
  | parity =>
    exact (F.marker d).normalized_motion (F.normalized d)
      (S.quotient_spin_energy ho (F.invisible d) (F.reverse d) hc hspin)
      (realMode_spin hμ hcf h hs hk hf hL hr hn d)
  | single i =>
    exact (F.marker d).normalized_motion (F.normalized d)
      (S.quotient_cube_energy ho (F.invisible d) (F.reverse d) hc M _ (Cube.axis_square i) (hact _))
      (M.axis_section hμ hcf h hs hk hf hL hr hn ho i d)
  | exchange i j _ =>
    exact (F.marker d).normalized_motion (F.normalized d)
      (S.quotient_cube_energy ho (F.invisible d) (F.reverse d) hc M _
        (Cube.exchange_square i j) (hact _))
      (M.exchange_section hμ hcf h hs hk hf hL hr hn ho i j d)

theorem transfer_motion (d : ℝ) (g : Generator) (z : Frame A hμ hcf d) :
    motion g (transfer F d z) = transfer F d (motion g z) := by
  apply (coord A hμ hcf d).injective
  rw [coord_motion,transfer_apply,transfer_apply,coord_motion]
  exact ((family_motion F hq hc ho M hspin hact d g).2 _).symm

end UniqueCFT.Report.Profile.Frame
end
