module

public import UniqueCFT.Model.Report.Null.PairFamily
public import UniqueCFT.Model.Report.Null.ArcInclusion
public import UniqueCFT.Lattice.Report.Arc.ProjectCommutator
public import UniqueCFT.Lattice.Report.Arc.LowerCommutator

/-! Restrict a differentiated exchange of the full level to the
scalar marks. Use the invariance of the lower marker and the
fact that the projection does not depend on the coefficient ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level scalarLevel symmetricLevel symmetricProjection)
open Spatial Filter
open scoped Classical RealInnerProductSpace TensorProduct Topology

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

private theorem project_invariant {B H E : Type} [CommRing B]
    [AddCommGroup H] [Module B H] [AddCommGroup E] [Module B E]
    (j : E →ₗ[B] H) (π : H →ₗ[B] E) {U V : Module.End B H} (he : U = V)
    (hv : (∀ y, π (V y) = π (V (j (π y)))) ∧ ∀ y, j (π (V (j y))) = V (j y)) :
    (∀ y, π (U y) = π (U (j (π y)))) ∧ ∀ y, j (π (U (j y))) = U (j y) := by
  subst V
  exact hv

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {b : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading b n P.menu.A}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T)

    {B : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] {c : Base B}
    {z : B ⊗[ℝ] Space P.menu.A}
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn c z (Arc.report c D z))

theorem projected_exchange (δ : Arc.Differential A B)
    (V : Arc.Local B P.menu.A) (hn₂ : 2 ≤ n)
    (hC : δ.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3))
      (F.marker 3).C = (G.marker 3).C)
    (hq : Resampling.realPart c z = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a z) (ho : Odd n)
    (Γ : MenuAction Cube.action P.menu)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w z)
    (hact : ∀ g, (Cube.action.relabel Γ.act g).SymmetricRing w z)
    (he : Arc.Posterior.Commutes (H := ↥(level hcf.1 3)) δ
      (G.marker 3).L (F.marker 3).M (F.marker 3).C V hn₂) :
    Arc.Posterior.Commutes (H := ↥(scalarLevel hμ hcf)) δ
      ((levelProject hμ hcf B 3).comp (G.marker 3).L) F.pairSection
      F.pairTransfer.toLinearMap V hn₂ := by
  have hinv := project_invariant (levelInclude hμ hcf B 3) (levelProject hμ hcf B 3) hC
    (G.arc_inclusion hq hp ho Γ hspin hact)
  exact Arc.project_commutator (H := ↥(level hcf.1 3)) (E := ↥(scalarLevel hμ hcf))
    (Y := P.menu.A) δ (symmetricLevel hμ hcf 3).subtype
    (symmetricProjection hμ hcf 3).toLinearMap (G.marker 3).L (F.marker 3).M (F.marker 3).C V
    (χ := fun j => Arc.taper hn₂ j 0) hinv.1 hinv.2 he

end UniqueCFT.Report.Null.LevelFamily
end
