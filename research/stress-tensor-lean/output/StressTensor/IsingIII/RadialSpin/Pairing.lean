module

public import StressTensor.IsingIII.RadialSpin.Proportional
public import StressTensor.Probe.Main
public import StressTensor.Shear.Cube
public import StressTensor.Joint.Fusion.Pair
public import StressTensor.KernelScale.Center
import StressTensor.Shear.Fusion.Record

/-! Read a tensor on the unit sphere against a separated background.
The exterior test is the product of the actual shell representatives.
It is chosen once for all polarizations at the marked point. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin

open MeasureTheory QFTInfra.Foundation UniqueCFT.Radial
open UniqueCFT.Coupling (shiftLp)
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    (W : Tensor →ₗ[ℝ] Space (Probe.law η p))

/-- Place the degree-three profile on each cubic shell. Magnetic slots
use the original magnetic unit on the variance-normalized probability space. -/
def data : Joint.ShellData (Probe.law η p) where
  stress q ρ H := shiftLp ((Probe.full h p).isSubsequentialScalingLimit ha) q
    (Shear.cube ρ (Shear.profile (Probe.scale h p) (W H) ρ))
  magnetic := Probe.representative h p

/-- Pairing with an arbitrary finite magnetic background. -/
def Single (K : MixedKernel) : Prop :=
  ∀ (m : ℕ) (q : Point 2) (y : Config 2 m), IsSeparated ![q] y →
    ∀ ρ : ℝ, 0 < ρ → Joint.Apart (Sum.elim ![q] y) ρ →
    ∃ G ∈ localSpace (Probe.law η p) (Joint.exterior q ρ),
      (G =ᵐ[(Probe.law η p).toMeasure] fun φ => ∏ j, Probe.representative h p (y j) ρ φ) ∧
      ∀ H : Tensor, K 1 m ![q] y ![H] = (ρ^3)⁻¹ *
        ⟪W H, shell (Probe.scale h p) ρ
          (shiftLp ((Probe.full h p).isSubsequentialScalingLimit ha) (-q) G)⟫

/-- The background may also contain any number of stress slots.
Every such slot uses the very same linear map as the marked point. -/
def Mixed (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (q : Point 2) (x : Config 2 k) (y : Config 2 m),
    IsSeparated (Fin.cons q x) y → ∀ (A : Fin k → Tensor) (ρ : ℝ), Joint.Room x y q ρ →
    ∃ G ∈ localSpace (Probe.law η p) (Joint.exterior q ρ),
      (G =ᵐ[(Probe.law η p).toMeasure] fun φ => ∏ i, (data h p ha W).slot x y A ρ i φ) ∧
      ∀ H : Tensor, K (k+1) m (Fin.cons q x) y (Fin.cons H A) = (ρ^3)⁻¹ *
        ⟪W H, shell (Probe.scale h p) ρ
          (shiftLp ((Probe.full h p).isSubsequentialScalingLimit ha) (-q) G)⟫

/-- Against an exterior test the cube projection drops out. The adjoint
translation moves the background to the origin before radial projection. -/
theorem stress_inner (q : Point 2) (ρ : ℝ) (H : Tensor) {G : Ambient (Probe.law η p)}
    (hG : G ∈ localSpace (Probe.law η p) (Joint.exterior q ρ)) :
    ⟪(data h p ha W).stress q ρ H, G⟫ = (ρ^3)⁻¹ *
      ⟪W H, shell (Probe.scale h p) ρ
        (shiftLp ((Probe.full h p).isSubsequentialScalingLimit ha) (-q) G)⟫ := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  let V := KernelScale.space (Probe.law η p) {y | ρ < dist y q}
  have hp : (data h p ha W).stress q ρ H =
      V.starProjection (shiftLp hμ q (Shear.profile (Probe.scale h p) (W H) ρ)) := by
    unfold V
    rw [KernelScale.projection_exterior hμ, shiftLp_add,
      neg_add_cancel, shiftLp_zero]
    rfl
  rw [hp, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (show G ∈ V from hG),
    Shear.profile, map_smul, real_inner_smul_left _ G _, ← place_apply hμ,
    ← Shear.Fusion.shell_dual]
  exact congrArg ((ρ^3)⁻¹ * ·) (real_inner_comm _ _)

variable {h p ha W} {K : MixedKernel}

theorem mixed_of_represents (hc : Joint.Coherent (data h p ha W))
    (hK : Joint.Represents (data h p ha W) K) : Mixed h p ha W K := by
  intro k m q x y hs A ρ hr
  obtain ⟨G, hu, hG⟩ := hr.test hc A
  exact ⟨G, hu, hG, fun H => (hr.head hs hK hG H).trans (stress_inner h p ha W q ρ H hu)⟩

theorem Mixed.single (hm : Mixed h p ha W K) : Single h p ha W K := by
  intro m q y hs ρ hρ ha'
  have hq : (Fin.cons q (Fin.elim0 : Config 2 0) : Config 2 1) = ![q] := by
    funext i
    rw [show i = 0 by omega]
    rfl
  have he (H : Tensor) : (Fin.cons H (Fin.elim0 : Fin 0 → Tensor) : Fin 1 → Tensor) = ![H] := by
    funext i
    rw [show i = 0 by omega]
    rfl
  obtain ⟨G, hu, hG, hread⟩ := hm 0 m q Fin.elim0 y (by rwa [hq]) Fin.elim0 ρ
    ⟨hρ, by rwa [hq]⟩
  refine ⟨G, hu, ?_, fun H => ?_⟩
  · simpa [Fintype.prod_sum_type, Joint.ShellData.slot, data] using hG
  · simpa only [hq, he] using hread H

end StressTensor.IsingIII.RadialSpin
end
