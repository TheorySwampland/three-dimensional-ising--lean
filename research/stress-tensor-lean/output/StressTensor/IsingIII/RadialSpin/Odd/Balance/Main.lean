module

public import StressTensor.IsingIII.RadialSpin.Odd.Balance.Linearity
import StressTensor.Joint.Probe.Product
import Mathlib.Tactic.Ring

/-! Separated translation and rotation fluxes of a symmetric current.
Multiplying the cutoff by a coordinate preserves compact support. The
product rule produces a symmetric term that cancels in the rotation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {d : ℝ} {J : Odd.Field μ} {χ : RealTest}

theorem moment_zero (hJ : Conserved hμ hcf.1 d J) {s : ℝ} (hs : 0 < s)
    {χ : RealTest} (hc : HasCompactSupport ⇑χ) {F G : Ambient μ} (hb : Bounded F)
    (hF : ∀ x ∈ tsupport ⇑χ, F ∈ localSpace μ (outsideAt x (2*s)))
    (hG : ∀ x ∈ tsupport ⇑χ, G ∈ localSpace μ (outsideAt x (2*s))) (j : Fin 3) :
    moment hμ hcf.1 d J s χ F G (fun _ => 1) j = 0 := by
  simp only [moment, one_mul]
  simp_rw [fun i x => bind_inner (insert_bounded hμ hcf.1 (hJ.mode i j) x s) hb G]
  exact weak_divergence hμ hcf (fun i => J i j) (fun i => hJ.mode i j) (hJ.div j) hs χ hc
    (fun x hx => Joint.Probe.packet_local hb (hF x hx) (hG x hx))

private def coordinate (hc : HasCompactSupport ⇑χ) (i : Fin 3) : RealTest :=
  let f := fun x : Point 2 => x i * χ x
  have hf : HasCompactSupport f := hc.mul_left
  have hd : ContDiff ℝ ∞ f := (contDiff_apply ℝ _ i).mul χ.smooth'
  hf.toSchwartzMap hd

private theorem coordinate_integral (hc : HasCompactSupport ⇑χ) {V : Point 2 → ℝ}
    (hV : Continuous V) (i k : Fin 3) :
    (∫ x, V x * partialTest k (coordinate hc i) x) =
      (Pi.single k 1 : Point 2) i * (∫ x, V x * χ x) +
      ∫ x, V x * (x i * partialTest k χ x) := by
  have h₁ : Integrable (fun x => V x * χ x) volume :=
    (hV.mul χ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h₂ : Integrable (fun x => V x * (x i * partialTest k χ x)) volume :=
    Continuous.integrable_of_hasCompactSupport
      (hV.mul ((continuous_apply i).mul (partialTest k χ).continuous))
      (Ward.partial_compact k hc).mul_left.mul_left
  rw [← integral_const_mul, ← integral_add (h₁.const_mul _) h₂]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  have hd := (hasFDerivAt_apply (𝕜 := ℝ) i x).fun_mul (χ.differentiable x).hasFDerivAt
  rw [Ward.partial_apply, Ward.partial_apply,
    show (coordinate hc i : Point 2 → ℝ) = (fun y => y i * χ y) from rfl, hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- The first coordinate moment is the negative of the corresponding
current entry integrated against the original scalar test. -/
theorem coordinate_moment (hJ : Conserved hμ hcf.1 d J) {s : ℝ} (hs : 0 < s)
    {χ : RealTest} (hc : HasCompactSupport ⇑χ) {F G : Ambient μ} (hb : Bounded F)
    (hF : ∀ x ∈ tsupport ⇑χ, F ∈ localSpace μ (outsideAt x (2*s)))
    (hG : ∀ x ∈ tsupport ⇑χ, G ∈ localSpace μ (outsideAt x (2*s))) (i j : Fin 3) :
    moment hμ hcf.1 d J s χ F G (fun x => x i) j =
      -(∫ x, Odd.bind (insertAt hμ hcf.1 d (J i j) x s) F G * χ x) := by
  have hi : HasCompactSupport ⇑(coordinate hc i) := hc.mul_left (f := fun x : Point 2 => x i)
  have hu : tsupport ⇑(coordinate hc i) ⊆ tsupport ⇑χ :=
    tsupport_mul_subset_right (f := fun x : Point 2 => x i)
  have hz := moment_zero hμ hcf hJ hs hi hb (fun x hx => hF x (hu hx))
    (fun x hx => hG x (hu hx)) j
  simp only [moment, one_mul] at hz
  simp_rw [fun k => coordinate_integral hc
    (bind_insert_continuous hμ hcf.1 (hJ.mode k j) s F G) i k, Finset.sum_add_distrib] at hz
  apply eq_neg_of_add_eq_zero_right
  simpa [moment, Pi.single_apply, ite_mul] using hz

theorem rotation_zero (hJ : Conserved hμ hcf.1 d J) {s : ℝ} (hs : 0 < s)
    {χ : RealTest} (hc : HasCompactSupport ⇑χ) {F G : Ambient μ} (hb : Bounded F)
    (hF : ∀ x ∈ tsupport ⇑χ, F ∈ localSpace μ (outsideAt x (2*s)))
    (hG : ∀ x ∈ tsupport ⇑χ, G ∈ localSpace μ (outsideAt x (2*s))) (i j : Fin 3) :
    Odd.rotation hμ hcf.1 d J s χ F G i j = 0 := by
  rw [Odd.rotation, coordinate_moment hμ hcf hJ hs hc hb hF hG,
    coordinate_moment hμ hcf hJ hs hc hb hF hG, hJ.symm i j, sub_self]

end StressTensor.IsingIII.RadialSpin.Odd
end
