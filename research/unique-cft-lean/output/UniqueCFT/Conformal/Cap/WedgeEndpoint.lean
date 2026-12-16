module

public import UniqueCFT.Conformal.Cap.WedgeVector
import Mathlib.Tactic.Ring

/-! Endpoint frames have one and the same physical energy coefficient.
No new probe normalization is introduced by time translation or by
the antiunitary reflection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Geometry.Cone GNS.Spectrum Diamond.Future Diamond.Domain Entropy.Sector MeasureTheory Set
open scoped InnerProductSpace Real

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {ρ τ : ℝ} (hρ : 0 < ρ)
    (hτ : τ ∈ Ioc (0:ℝ) 1) {A : GNS.space R →L[ℂ] GNS.space R}
    (hA : A ∈ completed hμ hR (-ρ) (2*ρ))

include hρ hτ hA

theorem shift_wedge_mean (T s b : ℝ) :
    let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
    Integrable (wedgeValue hμ hR (shiftVector R T ξ) s b) turn ∧
      mean (wedgeValue hμ hR (shiftVector R T ξ) s b) =
        (⟪ξ,energy (GNS.timeGroup R Diamond.time) ξ⟫_ℂ).re/2 * (s-b) := by
  have he := funext fun θ => (shift_wedge hμ hR hρ hτ hA T s b θ).2
  have hh := wedge_mean hμ hR hρ hτ hA (s+T) (b+T)
  dsimp only
  rw [he]
  exact ⟨hh.1,hh.2.trans (by ring)⟩

theorem past_wedge_mean (T s b : ℝ) :
    let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
    Integrable (wedgeValue hμ hR (pastVector R T ξ) s b) turn ∧
      mean (wedgeValue hμ hR (pastVector R T ξ) s b) =
        (⟪ξ,energy (GNS.timeGroup R Diamond.time) ξ⟫_ℂ).re/2 * (s-b) := by
  have he := funext fun θ => (past_wedge hμ hR hρ hτ hA T s b θ).2
  have hh := wedge_mean hμ hR hρ hτ hA (-b+T) (-s+T)
  have ht := turn_mean_reverse (wedge_period hμ hR _ _ _) hh.1 π
  dsimp only
  rw [he]
  exact ⟨ht.1,ht.2.trans (hh.2.trans (by ring))⟩

theorem past_wedge_opposite (T s b θ : ℝ) :
    let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
    wedgeValue hμ hR (pastVector R T ξ) s b θ =
      -wedgeValue hμ hR ξ (T-s) (T-b) (-θ) := by
  dsimp only
  rw [(past_wedge hμ hR hρ hτ hA T s b θ).2,
    show -b+T = T-b by ring,show -s+T = T-s by ring,show π-θ = -θ+π by ring]
  unfold wedgeValue
  rw [← wedge_duality]
  apply eq_neg_iff_add_eq_zero.mpr
  rw [add_comm]
  apply value_complement (wedge_regular hμ hR hρ hτ hA _ _ _)
  rw [wedge_duality]
  exact wedge_regular hμ hR hρ hτ hA _ _ _

end UniqueCFT.Cap
end
