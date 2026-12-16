module

public import UniqueCFT.Model.Report.Spatial.ArcGrid
public import UniqueCFT.Model.Report.Null.InnerLegs
public import UniqueCFT.Model.Report.Profile.OuterSample
public import UniqueCFT.Lattice.Report.Profile.ManyLimit

/-! The physical derivative of a normalized many-point sample splits
into the exterior lattice response and the interior terms. The split
retains every offset of both integer scales. -/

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
    (hu : L.state.PosteriorUnique)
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
    (F : L.ArcFamily hμ hcf hL hr b z)
    (G : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    (hM : δ.lowerMap (H := ↥(_root_.UniqueCFT.Radial.level hcf.1 3))
      (E := ↥(Null.localized P.menu.A)) (F.marker 3).M = (G.marker 3).M)
    (hC : δ.lowerMap (H := ↥(_root_.UniqueCFT.Radial.level hcf.1 3))
      (E := ↥(_root_.UniqueCFT.Radial.level hcf.1 3)) (F.marker 3).C = (G.marker 3).C)
    {Λ : Local A P.menu.A →ₗ[A] A} {ℓ : Local B P.menu.A →ₗ[B] B}
    (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ)
    (hΛ : L.ArcLaw b z Λ)
    {W : Local B P.menu.A}
    (hW : Ratio w a W (δ.dot.rTensor _ (L.arcInput b z)))
    (hflip : W = (tableSpin P.menu.flip).baseChange B W)
    (hG : ∀ d, W = (Cube.action.reading L.action.act d).baseChange B W)
    (hzero : ℓ W = 0)

open Arc.Far Filter
open Rigidity.Profile (Grid placeGrid radialCut site Config cell)
open _root_.UniqueCFT.Radial (scalarLevel)
open Profile (outerLegs ManyLimit)
open scoped Topology

variable {ι : Type*} [Fintype ι] (v : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf))
    (l : B →ₗ[ℝ] ℝ)

include hu hz hf hM hC hℓ hΛ hW hflip hG hzero

theorem arc_sample (k r : ℕ) (y : Grid (ι × Fin 3)) :
    (∑' t, Rigidity.Profile.exterior radialCut (site n k y) ((n:ℝ)^r / (n:ℝ)^k) (site n k t) *
      far_sample (outerLegs G (LevelFamily.projectedFrame hμ hcf δ v)) ℓ l W k y t) +
      (∑ i, innerValue C.ratio ℓ l δ (fun _ => F.pairSection) (fun _ => F.pairScale)
        v W i id k r (placeGrid y)) =
    l (δ.dot (Λ (bundle fun i => shiftA A P.menu.A (placeGrid y i)
      (F.pairSection ((F.pairTransfer.symm.toLinearMap^k) (v i)))))) := by
  have hh := L.arc_grid_response hu hμ hcf hL hr b c δ z hz hf G
    hℓ hΛ hW hflip hG hzero k r l (fun _ => F.pairSection)
      (fun i => (F.pairScale ^ k) (v i)) y
  dsimp only at hh
  obtain ⟨_,he,hs,hc⟩ := L.arc_admissible c (δ.project.toLinearMap.rTensor _ z)
  have hq := L.arc_code c _ (L.projected_origin b c δ.project z hz)
  have hlegs := F.inner_legs δ G hM hC L.action hq he L.spectral.odd hs hc v k (placeGrid y)
  have hb := (congrArg bundle hlegs).trans
    (Profile.outerLegs_apply G (LevelFamily.projectedFrame hμ hcf δ v) k y).symm
  rw [hb] at hh
  rw [add_comm]
  refine hh.symm.trans ?_
  simp only [F.pairScale_power]
  rfl

theorem arc_sample_limit (X : Config ι)
    {K : (ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf)) → A}
    (hK : ManyLimit Λ F.pairSection F.pairTransfer n X K)
    (d i j : ℕ) :
    Tendsto (fun s : ℕ =>
      let k := s+i+j
      let r := s/(d+1)+i
      let y := cell n k X
      (∑' t, Rigidity.Profile.exterior radialCut (site n k y) ((n:ℝ)^r / (n:ℝ)^k) (site n k t) *
        far_sample (outerLegs G (LevelFamily.projectedFrame hμ hcf δ v)) ℓ l W k y t) +
        (∑ a, innerValue C.ratio ℓ l δ (fun _ => F.pairSection) (fun _ => F.pairScale)
          v W a id k r (placeGrid y))) atTop (𝓝 (l (δ.dot (K v)))) := by
  have ht : Tendsto (fun s : ℕ => s+i+j) atTop atTop :=
    tendsto_atTop_mono (fun s => (Nat.le_add_right s i).trans (Nat.le_add_right _ j)) tendsto_id
  exact ((hK v (l.comp δ.dot)).comp ht).congr fun s =>
    (L.arc_sample hu hμ hcf hL hr b c δ z hz hf F G hM hC hℓ hΛ hW hflip hG hzero
      v l (s+i+j) (s/(d+1)+i) (cell n (s+i+j) X)).symm

end UniqueCFT.Report.Radial.CubeChart
end
