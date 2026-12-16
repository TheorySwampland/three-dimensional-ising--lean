module

public import UniqueCFT.Model.Report.Profile.OuterDiscard
public import UniqueCFT.Model.Report.Null.PairIntegral
public import UniqueCFT.Model.Report.Null.VacuumEnergy
public import UniqueCFT.Analysis.Rigidity.Profile.RadialCut
public import UniqueCFT.Analysis.Rigidity.Ward.GridLinear
import Mathlib.Tactic.NormNum

/-! The exterior part of the actual lattice response reduces to the
single regulated integral of the energy-three scalar insertion.
All higher energies are removed by averaging the volume offset. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open Profile
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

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
    {q : A ⊗[ℝ] Space P.menu.A}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))
    (G : MenuAction Cube.action P.menu)
    (hq : Resampling.realPart b q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w q)

open Rigidity.Profile
open Rigidity.Arc (inducedGroup inducedSpace)
open Rigidity.Ward (regulated Discard gapLevel)
open Filter
open scoped Topology

variable {τ : Type*} [Fintype τ] [DecidableEq τ] [Nontrivial τ]
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    (hℓ : StationaryLaw b w a q (Arc.Posterior.reverse w a q (Arc.report b D q))
      P.menu.flip (G.act Cube.negative) ℓ)
    {V : Arc.Local A P.menu.A} {w' : A ⊗[ℝ] ↥(scalarLevel hμ hcf)}
    {m d : ℕ} {z : Grid (τ × Fin 3)}

include hq hp ho hspin hg hℓ

theorem pair_discard
    (hv : Arc.ScalarDensity ℓ P.menu.flip (G.act Cube.negative) V)
    (hV : ∀ e < 3, (F.marker e).L V = 0)
    (he : Frame.transfer F 3 (Frame.output F 3 V) = ((n:ℝ)^3)⁻¹ • Frame.output F 3 V)
    (hw : Frame.output F 3 V = scalarFrame hμ hcf A w')
    (l : A →ₗ[ℝ] ℝ) (v : τ → A ⊗[ℝ] ↥(scalarLevel hμ hcf))
    (hd : 0 < d) (hx : site n m z ∈ (separation τ).region) :
    let _ := inducedGroup A
    let _ := inducedSpace A
    Discard (fun k j i =>
      let a' := k+i+j
      let b' := k/(d+1)+i
      let x := site n m z
      let y := cell n a' x
      (∑' t, exterior radialCut (site n a' y) ((n:ℝ)^b'/(n:ℝ)^a') (site n a' t) *
        far_sample (outerLegs F (fun i => scalarFrame hμ hcf A (v i))) ℓ l V a' y t) -
      l (regulated radialCut (((n:ℝ)⁻¹)^(gapLevel d k+j))
        (markedKernel (Option τ) ℓ F.pairSection F.pairTransfer n) w' x v)) := by
  let _ := inducedGroup A
  let _ := inducedSpace A
  have h₄ := F.fourth_energy hq hp ho hspin hℓ hv hV
  let u := fun i => scalarFrame hμ hcf A (v i)
  have hs := outer_discard F hq hp (Arc.report_matches b D q) ho hℓ h₄ hV l u
    radialCut_cutoff he hd hx
  refine hs.approx (fun j i => tendsto_const_nhds.congr' ?_)
  filter_upwards [Arc.Far.outer_radius hn hd i j 3 hx] with k hk'
  let ε := ((n:ℝ)⁻¹)^(gapLevel d k+j)
  have he' : 0 < ε := hk'.1
  have hg' : ((2:ℝ)+1)*ε < (separation τ).val (site n m z) :=
    (mul_lt_mul_of_pos_right (by norm_num : (2:ℝ)+1 < 3+1) he').trans_le hk'.2.2.2
  have hi : outerSlot u 3 (Frame.output F 3 V) (outerIntegral F ℓ l radialCut 3 (site n m z) ε) =
      l (regulated radialCut ε (markedKernel (Option τ) ℓ F.pairSection F.pairTransfer n)
        w' (site n m z) v) := by
    rw [hw]
    exact F.pair_integral G hq hp ho hspin hg hℓ l radialCut_cutoff he' hg' v w'
  dsimp only [ε,gapLevel,u] at hi ⊢
  rw [hi,sub_self]

end UniqueCFT.Report.Null.LevelFamily
end
