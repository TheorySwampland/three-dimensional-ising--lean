module

public import UniqueCFT.Model.Loop.Guard
public import UniqueCFT.Lattice.Roll.Thin

/-! Transfer only the two tapered wings separately at each radius.
The resulting remote-root bound keeps the original lattice sequence
and allows any positive compact interval of physical radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse
open Geometry.Collar.Band Selection GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {A B c ε : ℝ} (h : FixedArmLimit hμ hR α t) (hα : 0 < α)

/-- Paired-wing transfers in the order used for disk duality. -/
def GuardTransfer (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    (t : ℕ → ℝ) : Prop :=
  ∀ {τ η : ℝ}, τ ∈ Ioo (0:ℝ) 1 → 0 < η → -1 < τ-η → τ+η < 1 →
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ s > 0, Curve.Transfers (planeEntropy ν) (exp ∘ t)
      (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (base s ((1+x)*s) τ η)
      (Geometry.Collar.Band.openWing s ((1+x)*s) τ η false)
      (Geometry.Collar.Band.openWing s ((1+x)*s) τ η true)

variable (ht : GuardTransfer hμ hR t)
include h hα ht

theorem guard_small_reading : Roll.Guard.Small (planeEntropy ν) t := by
  intro τ η hτ hη hl hu d hd
  exact h.guard_reading hα hτ hη hl hu hd (ht hτ hη hl hu)

theorem thin_remote_log (hab : A ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop, (∫ u in A..B,
      Roll.Guard.signal (planeEntropy ν) y c (t j+u)) ≤ ε := by
  obtain ⟨_,_,he,hm,hs⟩ := h.masked
  exact Roll.Guard.thin hm he hα hs h.law (h.guard_small_reading hα ht) hab hc hε

theorem thin_remote (ha : 0 < A) (hab : A ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop, (∫ r in Ioc A B, (exp (t j))^2*r *
      Roll.Guard.remoteLoss (planeEntropy ν) y c (exp (t j)*r)) ≤ ε := by
  obtain ⟨_,_,he,hm,hs⟩ := h.masked
  exact Roll.Guard.thin_physical hm he hα hs h.law (h.guard_small_reading hα ht) ha hab hc hε

end UniqueCFT.FixedArmLimit
end
