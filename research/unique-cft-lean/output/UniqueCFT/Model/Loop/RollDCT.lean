module

public import UniqueCFT.Model.Loop.RollReading
import Mathlib.Tactic.Linarith

/-! The full-sequence integral limits for one contact law. The
limiting front does not depend on the selected sequence. Its short
initial part tends to zero with the same transverse test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum
open Selection Selection.Loop
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {x k κ ℓ C : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (ha : ∀ τ, FixedArmLimit hμ hR α τ → GNS.UnitAcross hμ hR τ)
    (hQ : Q.Centered) (hC : 0 < C) (hB : ∀ z, Q.weight z ≤ C)

include h hα ha hQ hC hB

theorem front_limit (hx : x ∈ Ioc 0 (1/32)) (hk : 0 ≤ k) (hh : 0 ≤ ℓ) (hb : k+2*(ℓ*C) ≤ x/2) :
    Tendsto (fun n => ∫ u, Q.frontRead (planeEntropy ν) (t n) x k ℓ u ∂Q.rollLaw)
      atTop (𝓝 (∫ u, frontCharge hμ hR Q x k ℓ u ∂Q.rollLaw)) :=
  h.integral_of_radii hα (F := fun v => ∫ u, Q.frontRead (planeEntropy ν) v x k ℓ u ∂Q.rollLaw)
    fun _ ht hg => (ht.front_passage hα ha hg hQ hC hB hx hk hh hb).2

theorem linear_limit (hκ : κ ∈ Ioc 0 1) (hx : x ∈ Ioc 0 (κ/2048))
    (hh : 0 ≤ ℓ) (hb : 2*(ℓ*C) ≤ x/2) :
    Tendsto (fun n => ∫ u, Q.linearRead (planeEntropy ν) (t n) x κ ℓ u ∂Q.rollLaw)
      atTop (𝓝 (∫ u, linearCharge hμ hR Q x κ ℓ u ∂Q.rollLaw)) :=
  h.integral_of_radii hα (F := fun v => ∫ u, Q.linearRead (planeEntropy ν) v x κ ℓ u ∂Q.rollLaw)
    fun _ ht hg => (ht.linear_passage hα ha hg hQ hC hB hκ hx hh hb).1

theorem integral_order (hκ : κ ∈ Ioc 0 1) (hx : x ∈ Ioc 0 (κ/2048))
    (hh : 0 ≤ ℓ) (hb : 2*(ℓ*C) ≤ x/2) :
    (∫ u, linearCharge hμ hR Q x κ ℓ u ∂Q.rollLaw) ≤
      ∫ u, frontCharge hμ hR Q x 0 ℓ u ∂Q.rollLaw := by
  obtain ⟨_,hf,hg⟩ := h.extract hα
  exact ((h.subsequence hf).linear_passage hα ha hg hQ hC hB hκ hx hh hb).2

theorem integral_shrink (hx : x ∈ Ioc 0 (1/32)) (hk : 0 ≤ k)
    (hh : 0 ≤ ℓ) (hb : k+2*(ℓ*C) ≤ x/2) (hk' : k < x/2) :
    Tendsto (fun v => ∫ u, frontCharge hμ hR Q x k (v*ℓ) u ∂Q.rollLaw)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨_,hf,hg⟩ := h.extract hα
  refine (h.subsequence hf).average_shrink hα hg hQ hC hB hx hk hh hb hk' ?_
  intro m hm
  exact (h.subsequence hf).front_point hα ha hg hQ hB hx hk hm.1
    (by linarith only [hb,mul_le_mul_of_nonneg_right hm.2 hC.le])

end UniqueCFT.FixedArmLimit
end
