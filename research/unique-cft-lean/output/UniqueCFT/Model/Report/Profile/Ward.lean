module

public import UniqueCFT.Model.Report.Profile.Levels
public import UniqueCFT.Model.Report.Profile.Higher
public import UniqueCFT.Model.Report.Null.ArcGap
public import UniqueCFT.Lattice.Report.Arc.Far.Ward

/-! The true posterior insertion differs from the coefficient at level
three by an absolutely summable tail with a positive power margin.
Only the levels strictly lower than three must vanish on the insertion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical TensorProduct

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}

open _root_.UniqueCFT.Radial (level finite_level)

open Rigidity.Profile
open _root_.UniqueCFT.Report.Profile.Frame (input output coord transfer)

variable (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)

variable (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)
include hq hc ht ho

theorem critical_ward_projected {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (V : Arc.Local A P.menu.A)
    (hv : ∀ e < 3, (G.marker e).L V = 0)
    (ι : X →L[ℝ] Frame A hμ hcf 3) (π : Frame A hμ hcf 3 →L[ℝ] X)
    (f : Site → X →L[ℝ] X)
    (he : ∀ z x, f z x = π (output G 3
      (Arc.prod A P.menu.A (input G 3 (ι x)) (shiftA A P.menu.A z V)))) :
    let K₃ := Rigidity.Profile.kernel
      (V := Frame A hμ hcf 3 →L[ℝ] Frame A hμ hcf 3 →L[ℝ] Frame A hμ hcf 3)
      n (coupling (transfer G 3) (transfer G 3) (transfer G 3)) (levelPair G 3 3 3)
    let g := fun z => π.comp (((K₃ z).flip (output G 3 V)).comp ι)
    ∃ c > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Site, 1 < ‖realPoint z‖ →
      ‖f z - g (realPoint z)‖ ≤ C/‖realPoint z‖^(3+c) := by
  intro K₃ g
  apply Arc.Far.Beyond.ward (f := fun z => f z - g (realPoint z))
  apply Arc.Far.Beyond.operator
  intro x l
  let v := ι x
  let u := output G 3 V
  let L := l.comp π.toLinearMap
  let L' := L.comp (coord A hμ hcf 3).symm.toLinearMap
  have hu : input G 3 u = (G.marker 3).M ((G.marker 3).L V) := by
    unfold u
    rw [Frame.input_apply,Frame.output_apply,LinearEquiv.apply_symm_apply]
  have hh (e : ℝ) (he' : 3 < e) (y : A ⊗[ℝ] ↥(level hcf.1 e)) :
      Arc.Far.Beyond 3 (Arc.sample (H := ↥(level hcf.1 3)) (G.marker 3).L L'
        (input G 3 v) ((G.marker e).M y)) :=
    higher G hq hc ht ho (coord A hμ hcf 3 v) L' 3 (by norm_num) e he' y
  have hh' : Arc.Far.Beyond 3 (fun z =>
      Arc.sample (H := ↥(level hcf.1 3)) (G.marker 3).L L' (input G 3 v)
        ((G.marker 3).M ((G.marker 3).L V)) z - l (g (realPoint z) x)) := by
    obtain ⟨C,hC,hk⟩ := (critical_pair G hq hc ht ho 3 3 3).integer_read_error 4
      (Arc.Far.evaluatePair v u L)
    refine ⟨4,by norm_num,C,hC,fun z hz => ?_⟩
    rw [← hu]
    exact hk z hz
  have hz := (G.spectrum hq hc).principal (H := ↥(level hcf.1 3)) (L := (G.marker 3).L)
    (J := input G 3 v) (V := V) (r := 3) (G.continuous 3) (G.annihilates 3) hc L' hv hh hh'
  change Arc.Far.Beyond 3 (fun z => l (f z x - g (realPoint z) x))
  simp only [map_sub,he]
  exact hz

theorem critical_ward (V : Arc.Local A P.menu.A) (hv : ∀ e < 3, (G.marker e).L V = 0)
    (f : Site → Frame A hμ hcf 3 →L[ℝ] Frame A hμ hcf 3)
    (he : ∀ z x, f z x = output G 3
      (Arc.prod A P.menu.A (input G 3 x) (shiftA A P.menu.A z V))) :
    let K₃ := Rigidity.Profile.kernel
      (V := Frame A hμ hcf 3 →L[ℝ] Frame A hμ hcf 3 →L[ℝ] Frame A hμ hcf 3)
      n (coupling (transfer G 3) (transfer G 3) (transfer G 3)) (levelPair G 3 3 3)
    let g := fun z => (K₃ z).flip (output G 3 V)
    ∃ c > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Site, 1 < ‖realPoint z‖ →
      ‖f z - g (realPoint z)‖ ≤ C/‖realPoint z‖^(3+c) := by
  simpa only [ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp] using!
    critical_ward_projected G hq hc ht ho V hv (ContinuousLinearMap.id ℝ _)
      (ContinuousLinearMap.id ℝ _) f he

end UniqueCFT.Report.Profile
end
