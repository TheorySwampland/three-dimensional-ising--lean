module

public import UniqueCFT.Model.Report.Profile.FrameSymmetry
public import UniqueCFT.Model.Report.Null.PairFamily
public import UniqueCFT.Lattice.Report.Null.SectionSymmetry

/-! The lifted section need only intertwine the cubic generators
modulo the invisible submodule. On scalar input each generator
therefore changes the section by an invisible vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Radial (level scalarLevel)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Report.Profile
open scoped Classical TensorProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

section

variable {A E N H : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup N] [Module ℝ N]
    {B : Base A} {D : Mode ℝ E N H} {Q : System B (D.scalar A)}
    {S : Module.End ℝ E} {T : Module.End ℝ H} (m : Marker Q)

theorem Marker.section_mod (hm : ∀ y, m.L ((D.scalar A).U y) = y)
    (hs : QuotientSymmetry Q (S.baseChange A))
    (hu : ∀ y, S (D.U y) = D.U (T y)) (v : A ⊗[ℝ] H) :
    S.baseChange A (m.M v) - m.M (T.baseChange A v) ∈ LinearMap.range Q.σ :=
  m.equivariant_M_mod hm _ (T.baseChange A) hs.commute hs.preserve
    (fun y => sub_eq_zero.mpr (base_section A hu y) ▸ Submodule.zero_mem _) v

end

namespace LevelFamily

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
    (G : MenuAction Cube.action P.menu) (ho : Odd n) (hp : Resampling.RegularEnergy w a q)
    (hs' : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w q)
    (S : Arc.Posterior.Solved w a q (Arc.report B D q))

include ho hp hs' hg S

theorem generator_section (g : Generator) (y : A ⊗[ℝ] ↥(level hcf.1 3)) :
    (Frame.label G g).reading.baseChange A ((F.marker 3).M y) -
      (F.marker 3).M ((levelAction hμ hcf 3 g).baseChange A y) ∈ Resampling.extended B w a q := by
  rw [← F.invisible 3]
  cases g with
  | parity =>
    exact (F.marker 3).section_mod (F.normalized 3)
      (S.quotient_spin_energy ho (F.invisible 3) (F.reverse 3) hp hs')
      (realMode_spin hμ hcf h hs hk hf hL hr hn 3) y
  | single i =>
    exact (F.marker 3).section_mod (F.normalized 3)
      (S.quotient_cube_energy ho (F.invisible 3) (F.reverse 3) hp G _ (Cube.axis_square i) (hg _))
      (G.axis_section hμ hcf h hs hk hf hL hr hn ho i 3) y
  | exchange i j _ =>
    exact (F.marker 3).section_mod (F.normalized 3)
      (S.quotient_cube_energy ho (F.invisible 3) (F.reverse 3) hp G _
        (Cube.exchange_square i j) (hg _))
      (G.exchange_section hμ hcf h hs hk hf hL hr hn ho i j 3) y

theorem pairSection_generator (g : Generator) (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    (Frame.label G g).reading.baseChange A (F.pairSection y) - F.pairSection y ∈
      Resampling.extended B w a q := by
  have ht := F.generator_section G ho hp hs' hg S g (levelInclude hμ hcf A 3 y)
  rw [PairMarker.included_fixed hμ hcf] at ht
  exact ht

end LevelFamily
end UniqueCFT.Report.Null
end
