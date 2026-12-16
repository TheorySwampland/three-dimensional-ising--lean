module

public import UniqueCFT.Model.Report.Spatial.ArcDensity
public import UniqueCFT.Model.Report.Null.ArcSpatial
public import UniqueCFT.Lattice.Report.Arc.LowerCommutator
public import UniqueCFT.Model.Report.Profile.LevelPower

/-! The energy-three exchange at a lifted zero of the analytic
germ. Both the resampling equation and the density transport come
from that same zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Lift MeasureTheory Filter
open _root_.UniqueCFT.Radial (level)
open scoped Classical TensorProduct Topology

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {U : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g U} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Local L.state.K R) (hr : R < 1/2)
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Arc.Differential A B) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0) (hf : Arc.taylorValue b z L.germ.drift = 0)
    (F : L.ArcFamily hμ hcf hL hr b z)
    (G : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    (hM : δ.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(Null.localized P.menu.A)) (F.marker 3).M = (G.marker 3).M)
    (hC : δ.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3)) (F.marker 3).C = (G.marker 3).C)
    {ℓ : Arc.Local B P.menu.A →ₗ[B] B}
    (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ)
    {V : Arc.Local B P.menu.A}
    (hV : Arc.Ratio w a V (δ.dot.rTensor _ (L.arcInput b z)))
    (hv : Arc.ScalarDensity ℓ P.menu.flip (L.action.act Cube.negative) V)

include hz hf hM hC hℓ hV hv

theorem arc_full_commutator :
    Arc.Posterior.Commutes (Y := P.menu.A) (A := A) (B := B) (n := n) (H := ↥(level hcf.1 3)) δ
      (G.marker 3).L (F.marker 3).M (F.marker 3).C V C.ratio := by
  have hz₀ := L.projected_origin b c δ.project z hz
  have hs := L.arc_admissible c (δ.project.toLinearMap.rTensor _ z)
  have applyExchange := Arc.Posterior.lower_commutator (H := ↥(level hcf.1 3))
    (Y := P.menu.A) (A := A) (B := B) (n := n)
    (q := L.arcInput b z) (T := L.arcReading b z)
    (r := L.arcInput c (δ.project.toLinearMap.rTensor _ z))
    (T' := L.arcReading c (δ.project.toLinearMap.rTensor _ z))
    (b := b) (c := c) (w := w) (a := a) (V := V)
    (ℓ := ℓ) (φ := P.menu.flip) (ψ := L.action.act Cube.negative)
    (M := (F.marker 3).M) (C := (F.marker 3).C) (L := (G.marker 3).L)
    (M' := (G.marker 3).M) (C' := (G.marker 3).C) (D := δ)
    C.ratio
  refine applyExchange ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact L.arc_solved b z hz
  · exact (L.arc_admissible b z).2.1
  · exact L.spectral.odd
  · exact L.arc_word b z hz hf
  · exact hV
  · as_aux_lemma => exact G.continuous 3
  · exact L.arcInput_project b c δ.project z hz
  · exact L.arcReading_project b c δ.project z hz
  · as_aux_lemma => exact hM
  · as_aux_lemma => exact hC
  · as_aux_lemma => exact (G.marker 3).LM
  · as_aux_lemma => exact Profile.critical_right F 3
  · as_aux_lemma => exact G.annihilates 3
  · as_aux_lemma => exact Profile.critical_left G 3
  · as_aux_lemma =>
      have he := L.arc_symmetricRows c _ hz₀ hℓ
      unfold arcReverse at he
      exact he
  · exact hv
  · as_aux_lemma =>
      have he := L.arcInsertion_scalar b c δ z hz hf hℓ
      unfold arcInsertion arcReverse at he
      exact he
  · as_aux_lemma =>
      have he := L.arc_zero b c δ z hz hf hV hv.even.symm
      unfold arcInsertion arcReverse at he
      exact he
  · as_aux_lemma =>
      exact G.spatial (L.arc_code c _ hz₀) hs.2.1 L.spectral.odd L.action hs.2.2.1
        (hs.2.2.2 Cube.negative) hℓ

end UniqueCFT.Report.Radial.CubeChart
end
