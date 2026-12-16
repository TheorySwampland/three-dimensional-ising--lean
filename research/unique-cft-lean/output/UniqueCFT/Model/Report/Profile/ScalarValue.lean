module

public import UniqueCFT.Model.Report.Profile.ScalarKernel
public import UniqueCFT.Model.Report.Null.CubeReading

/-! A scalar insertion has no unprojected component in its marked
value. The kernel with the output still unprojected is continuous
away from the collision, so its annulus can be projected afterwards. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null Spatial
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete inducedOperator)
open Rigidity.Profile
open _root_.UniqueCFT.Report.Profile.Frame (output)
open scoped Classical TensorProduct

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    {b : Base A} {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading b n P.menu.A}
    {c : Base B} {q' : B ⊗[ℝ] Space P.menu.A} {T' : Arc.Reading c n P.menu.A}
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn c q' T')

local notation "W" => B ⊗[ℝ] (scalarLevel hμ hcf)

local notation "E" => Frame B hμ hcf 3

theorem legKernel_continuous (hq : Resampling.realPart c q' = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q') (ht : T'.Matches D q') (ho : Odd n)
    (V : Arc.Local B P.menu.A) :
    let _ := inducedGroup W
    let _ := inducedSpace W
    ContinuousOn (fun z => ((threeKernel G z).flip (output G 3 V)).comp
      (scalarIn B hμ hcf)) {z | z ≠ 0} := by
  let _ := inducedGroup W
  let _ := inducedSpace W
  let L : (E →L[ℝ] E →L[ℝ] E) →ₗ[ℝ] (W →L[ℝ] E) :=
    { toFun := fun T => (T.flip (output G 3 V)).comp (scalarIn B hμ hcf)
      map_add' := fun S T => by ext x; simp
      map_smul' := fun k T => by ext x; simp }
  have hu : ContinuousOn (threeKernel G) {z | z ≠ 0} :=
    (critical_pair G hq hc ht ho 3 3 3).smooth.continuousOn.mono
      (fun _ hz => norm_pos_iff.mpr hz)
  exact L.continuous_of_finiteDimensional.comp_continuousOn hu

theorem output_scalar (G : LevelFamily hμ hcf h hs hk hf hL hr hn c q' (Arc.report c D q'))
    (M : MenuAction Cube.action P.menu) (ho : Odd n)
    (hp : Resampling.RegularEnergy w a q')
    (hs' : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q')
    (hq : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q')
    (S : Arc.Posterior.Solved w a q' (Arc.report c D q'))
    (V : Arc.Local B P.menu.A)
    (hV : V = (tableSpin P.menu.flip).baseChange B V)
    (hG : ∀ g, V = (Cube.action.reading M.act g).baseChange B V) :
    output G 3 V = scalarIn B hμ hcf (levelProject hμ hcf B 3 ((G.marker 3).L V)) := by
  have he := mark_reading_energy hμ hcf h hs hk hf hL hr hn (G.marker 3)
    (G.normalized 3) M ho (G.invisible 3) (G.reverse 3) hp hs' hq S V hV hG
  rw [scalarIn_apply, he]
  rfl

end UniqueCFT.Report.Profile
end
