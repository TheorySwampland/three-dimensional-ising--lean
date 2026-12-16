module

public import UniqueCFT.Model.Report.Profile.Result
public import UniqueCFT.Model.Report.Profile.LevelPower
public import UniqueCFT.Lattice.Report.Arc.Far.Table
import Mathlib.Tactic.Linarith

/-! A posterior pair at arbitrary physical levels decays at every
strictly smaller nonnegative exponent than the input energy sum less
the output energy. The polynomial losses from the finite ring are
absorbed within this strict gap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical TensorProduct

set_option maxHeartbeats 900000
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
open Rigidity.Arc (inducedGroup inducedSpace)

variable (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)

include hq hc ht ho

theorem critical_pair_beyond (d e f : ℝ) (v : A ⊗[ℝ] ↥(level hcf.1 d))
    (x : A ⊗[ℝ] ↥(level hcf.1 e)) (l : A ⊗[ℝ] ↥(level hcf.1 f) →ₗ[ℝ] ℝ)
    {r : ℝ} (hr₀ : 0 ≤ r) (he : r < d+e-f) :
    Arc.Far.Beyond r (Arc.sample (H := ↥(level hcf.1 f)) (G.marker f).L l ((G.marker d).M v) ((G.marker e).M x)) := by
  let _ := finite_level hμ hcf.1 d
  let _ := finite_level hμ hcf.1 e
  let _ := finite_level hμ hcf.1 f
  let V := A ⊗[ℝ] ↥(level hcf.1 d)
  let W := A ⊗[ℝ] ↥(level hcf.1 e)
  let Z := A ⊗[ℝ] ↥(level hcf.1 f)
  let _ := inducedGroup V
  let _ := inducedSpace V
  let _ := inducedGroup W
  let _ := inducedSpace W
  let _ := inducedGroup Z
  let _ := inducedSpace Z
  obtain ⟨X,hX,h₁⟩ := critical_level_power G d
  obtain ⟨E,hE,h₂⟩ := critical_level_power G e
  obtain ⟨F,hF,h₃⟩ := critical_level_power G f
  let J : V →ₗ[ℝ] Arc.Local A P.menu.A := (G.marker d).M.restrictScalars ℝ
  let U : W →ₗ[ℝ] Arc.Local A P.menu.A := (G.marker e).M.restrictScalars ℝ
  have hscheme := critical_table_scheme (V := V) (W := W) (Z := Z)
    (H := ↥(level hcf.1 f)) (L := (G.marker f).L) (π := LinearMap.id)
    (J := J) (U := U) (X := X) (E := E) (F := F)
    G hq hc ht ho (G.continuous f) (G.annihilates f)
    (fun Y => (critical_left G f Y).trans (hF _).symm)
    (fun y => by rw [hX]; exact critical_right G d y)
    (fun y => by rw [hE]; exact critical_right G e y)
  exact Arc.Far.table_beyond (V := V) (W := W) (Z := Z) (H := ↥(level hcf.1 f))
    (L := (G.marker f).L) (D := LinearMap.id) (J := J) (U := U)
    hscheme h₁ h₂ h₃ hr₀ he v x l

theorem higher (v : A ⊗[ℝ] ↥(level hcf.1 3)) (l : A ⊗[ℝ] ↥(level hcf.1 3) →ₗ[ℝ] ℝ)
    (r : ℝ) (hr₀ : 0 ≤ r) (e : ℝ) (he : r < e) (x : A ⊗[ℝ] ↥(level hcf.1 e)) :
    Arc.Far.Beyond r (Arc.sample (H := ↥(level hcf.1 3)) (G.marker 3).L l ((G.marker 3).M v) ((G.marker e).M x)) :=
  critical_pair_beyond G hq hc ht ho 3 e 3 v x l hr₀ (by linarith only [he])

end UniqueCFT.Report.Profile
end
