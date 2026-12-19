module

public import StressTensor.IsingIII.RadialSpin.Odd.Magnet.Main
public import StressTensor.IsingIII.RadialSpin.Pairing
import StressTensor.Shear.Fusion.Record
import UniqueCFT.Analysis.HarmonicProfile
import UniqueCFT.Conformal.Radial.ProductPole
import Mathlib.Tactic.Linarith

/-! Replace round insertions by their cubic representatives. Both may
be tested against the exterior of a cube of the given radius. The
variance conversion occurs exactly once for each magnetic slot. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {W : Tensor →ₗ[ℝ] Space (Probe.law η p)} {K : MixedKernel}
    {x y : Point 2} {r s : ℝ} {F : Ambient (Probe.law η p)}

private theorem far_cube (hxy : r + s < dist x y) : insideAt y s ⊆ Joint.exterior x r := by
  intro w hw
  have hd : dist w y < s := by
    rw [dist_eq_norm]
    exact (UniqueCFT.norm_le_euclidean_radius _).trans_lt hw
  change r < dist w x
  rw [dist_comm]
  linarith only [hxy, hd, dist_triangle x w y]

/-- Enlarge the quarter-radius magnetic shell to the radius of the
round insertion while keeping its exterior pairing. -/
theorem magnet_cube (hr : 0 < r)
    (hF : F ∈ localSpace (Probe.law η p) (Joint.exterior x r)) :
    ⟪insertAt ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) Δ
      (magnet h p) x r, F⟫ = ⟪(Joint.probeScale η p)⁻¹ • Probe.representative h p x r, F⟫ := by
  have ho : F ∈ localSpace (Probe.law η p) (outsideAt x r) := by
    refine localSpace_mono _ ?_ hF
    intro w hw
    change r < dist w x at hw
    rw [dist_eq_norm] at hw
    exact hw.trans_le (UniqueCFT.norm_le_euclidean_radius _)
  rw [magnet_pair h p ha hr ho, real_inner_smul_left _ F _, real_inner_smul_left _ F _,
    (Probe.representative_shell h p x).pair (by linarith : 0 < r/4) (by linarith) hF]

theorem stress_cube (A : Tensor)
    (hF : F ∈ localSpace (Probe.law η p) (Joint.exterior x r)) :
    ⟪insertAt ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) 3
      (W A) x r, F⟫ = ⟪(data h p ha W).stress x r A, F⟫ := by
  rw [stress_inner h p ha W x r A hF, real_inner_comm _ (W A), Shear.Fusion.shell_dual,
    insertAt, real_inner_smul_left _ F _, show r^(3:ℝ) = r^3 by simp]

/-- All separated mixed moments are represented directly by round
insertions, with different positive radii allowed at every point. -/
theorem mixed_moment (hc : Joint.Coherent (data h p ha W))
    (hK : Joint.Represents (data h p ha W) K)
    {k n : ℕ} (x : Config 2 k) (y : Config 2 n) (A : Fin k → Tensor)
    (s : Fin k → ℝ) (r : Fin n → ℝ)
    (hr : Joint.DisjointRadii (Sum.elim x y) (Sum.elim s r))
    (hm : ∀ i, Mode (Probe.scale h p) 3 (W (A i))) :
    (∫ ω, (∏ i, insertAt ((Probe.full h p).isSubsequentialScalingLimit ha)
      (Probe.scale h p) 3 (W (A i)) (x i) (s i) ω) *
      ∏ j, insertAt ((Probe.full h p).isSubsequentialScalingLimit ha)
        (Probe.scale h p) Δ (magnet h p) (y j) (r j) ω ∂(Probe.law η p).toMeasure) =
      (Joint.probeScale η p)⁻¹ ^ n * K k n x y A := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  let t := Sum.elim s r
  let q := Sum.elim x y
  let d : Fin k ⊕ Fin n → ℝ := Sum.elim (fun _ => 3) (fun _ => Δ)
  let v : Fin k ⊕ Fin n → Space (Probe.law η p) :=
    Sum.elim (fun i => W (A i)) (fun _ => magnet h p)
  let c : Fin k ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun _ => (Joint.probeScale η p)⁻¹)
  let f := fun i => insertAt hμ (Probe.scale h p) (d i) (v i) (q i) (t i)
  let g := fun i => (data h p ha W).slot x y A (t i) i
  have hv : ∀ i, Mode (Probe.scale h p) (d i) (v i) := by
    rintro (i | j)
    · exact hm i
    · exact (magnet_facts h p ha).2.2.1
  have he : integralProduct (μ := Probe.law η p) f =
      integralProduct (μ := Probe.law η p) (fun i => c i • g i) := by
    refine integralProduct_exchange (U := fun i => Joint.exterior (q i) (t i))
      (fun i => insert_bounded hμ _ (hv i) _ _) ?_ ?_ ?_ ?_
    · intro i
      exact Bounded.smul ((hc.slot x y A i).bound _ (hr.1 i)) _
    · intro i j hij
      exact localSpace_mono _ (far_cube (hr.2 i j hij))
        (insert_inside hμ _ _ _ _ (hr.1 j))
    · intro i j hij
      exact Submodule.smul_mem _ _ ((hc.slot x y A j).far (hr.1 j) (hr.2 i j hij))
    · rintro (i | j) G hG
      · rw [show c (.inl i) = 1 from rfl, one_smul]
        exact stress_cube h p ha (W := W) (A i) hG
      · exact magnet_cube h p ha (hr.1 (.inr j)) hG
  rw [integralProduct_smul, show (∏ i, c i) = (Joint.probeScale η p)⁻¹ ^ n by
    simp [c, Fintype.prod_sum_type], integralProduct, integralProduct] at he
  rw [hK.variable hc x y A (Sum.elim s r) hr]
  simp only [Fintype.prod_sum_type] at he ⊢
  exact he

end StressTensor.IsingIII.RadialSpin.Odd
end
