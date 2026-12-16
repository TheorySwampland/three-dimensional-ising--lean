module

public import UniqueCFT.Model.Report.Spatial.ArcChannel
public import UniqueCFT.Model.Report.Null.PairDiscard
public import UniqueCFT.Analysis.Rigidity.Ward.GridLinear

/-! The exterior term of the stationary response reduces to the
single regulated insertion. The radial coefficient is the actual
tangent mark. Both offsets use the same integer lattice sample as the
interior sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Lift.Local L.state.K R) (hr : R < 1/2)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Differential A B) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0)
    (hf : taylorValue b z L.germ.drift = 0)
    (G : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    {ℓ : Local B P.menu.A →ₗ[B] B}
    (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ)
    {W : Local B P.menu.A}
    (hW : Ratio w a W (δ.dot.rTensor _ (L.arcInput b z)))
    (hflip : W = (tableSpin P.menu.flip).baseChange B W)
    (hG : ∀ d, W = (Cube.action.reading L.action.act d).baseChange B W)
    (hzero : ℓ W = 0)

open Arc.Far Filter
open Rigidity.Profile (Grid placeGrid radialCut site Config cell)
open _root_.UniqueCFT.Radial (scalarLevel)
open Profile (outerLegs markedKernel)
open Rigidity.Arc (inducedGroup inducedSpace)
open Rigidity.Ward (Discard regulated gapLevel)
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] (v : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf))
    (l : B →ₗ[ℝ] ℝ)

include hz hf hℓ hW hflip hG hzero

theorem arc_exterior {d m : ℕ} {y : Grid (ι × Fin 3)}
    (hd : 0 < d) (hx : site n m y ∈ (Rigidity.Profile.separation ι).region) :
    let _ := inducedGroup B
    let _ := inducedSpace B
    Discard (fun k j i =>
      let a := k+i+j
      let r := k/(d+1)+i
      let X := site n m y
      let u := cell n a X
      (∑' t, Rigidity.Profile.exterior radialCut (site n a u) ((n:ℝ)^r / (n:ℝ)^a) (site n a t) *
        far_sample (outerLegs G (LevelFamily.projectedFrame hμ hcf δ v)) ℓ l W a u t) -
      l (regulated radialCut (((n:ℝ)⁻¹)^(gapLevel d k+j))
        (markedKernel (Option ι) ℓ G.pairSection G.pairTransfer n)
        (levelProject hμ hcf B 3 ((G.marker 3).L W)) X
        (fun i => δ.project.toLinearMap.rTensor _ (v i)))) := by
  let z' := δ.project.toLinearMap.rTensor _ z
  obtain ⟨_,hp,hs,hg⟩ := L.arc_admissible c z'
  have hq := L.arc_code c z' (L.projected_origin b c δ.project z hz)
  have hv := L.scalar_of_cube hflip hG hzero
  have hl := L.arc_density_lower hμ hcf hL hr b c δ z hz hf G hW hflip hG hℓ hzero
  have he := L.arc_frame_fixed hμ hcf hL hr b c δ z hz hf G hW hflip hG
  have hw := L.arc_scalar_frame hμ hcf hL hr b c δ z hz G hflip hG
  exact G.pair_discard L.action hq hp L.spectral.odd hs hg hℓ hv hl he hw l
    (fun i => δ.project.toLinearMap.rTensor _ (v i)) hd hx

end UniqueCFT.Report.Radial.CubeChart
end
