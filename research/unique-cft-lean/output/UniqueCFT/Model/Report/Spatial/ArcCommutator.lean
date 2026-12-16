module

public import UniqueCFT.Model.Report.Spatial.ArcFull
public import UniqueCFT.Model.Report.Null.ProjectedExchange

/-! Restrict the energy-three exchange to the invariant scalar
subspace. The projected lower endomorphism is the actual lower
marker, so its two invariance identities apply before taking limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Lift MeasureTheory Filter
open _root_.UniqueCFT.Radial (level scalarLevel)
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

theorem arc_commutator :
    Arc.Posterior.Commutes (Y := P.menu.A) (A := A) (B := B) (n := n)
      (H := ↥(scalarLevel hμ hcf)) δ
      ((levelProject hμ hcf B 3).comp (G.marker 3).L) F.pairSection
      F.pairTransfer.toLinearMap V C.ratio := by
  let z₀ := δ.project.toLinearMap.rTensor _ z
  have hz₀ := L.projected_origin b c δ.project z hz
  have ha := L.arc_admissible c z₀
  exact F.projected_exchange (q := L.arcInput b z) (T := L.arcReading b z)
    (z := L.arcInput c z₀) G δ V C.ratio hC
    (L.arc_code c z₀ hz₀) ha.2.1 L.spectral.odd L.action ha.2.2.1 ha.2.2.2
    (L.arc_full_commutator hμ hcf hL hr b c δ z hz hf F G hM hC hℓ hV hv)

end UniqueCFT.Report.Radial.CubeChart
end
