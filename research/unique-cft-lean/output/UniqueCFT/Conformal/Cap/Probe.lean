module

public import UniqueCFT.Conformal.Cap.Directional
public import UniqueCFT.Conformal.Cap.WedgeEndpoint
public import UniqueCFT.Conformal.Cap.Axis
public import UniqueCFT.Conformal.Cap.Constant
public import UniqueCFT.Conformal.Cap.Mean
public import UniqueCFT.Conformal.Sector.Transfer.Probe

/-! The physical endpoint values of a heated local probe. Both ends
use its original energy and the angular mean of the same nonnegative
charge. The upper endpoint reverses the angular parametrization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum Diamond.Future Diamond.Domain Entropy.Sector Set MeasureTheory
open Geometry.Sector Geometry.Cone
open scoped InnerProductSpace Real

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R) {t : ℝ} {x : GNS.space R}

theorem cap_control (ht : 0 < t) (hv : Admits (completedGround hμ hR) x (vertical t))
    (hw : ∀ θ, Regular (GNS.vacuum R) x (face hμ hR t 0 θ))
    (hi : Integrable (wedgeValue hμ hR x t 0) turn) :
    (∀ θ, Admits (completedGround hμ hR) x (tilted 0 t θ)) ∧
    Integrable (fun θ => reading (completedGround hμ hR) x (tilted 0 t θ)) turn := by
  have hu (θ : ℝ) : (completedGround hμ hR).net.alg (cone (tilted 0 t θ)) ≤
      face hμ hR t 0 θ := by
    rw [tilted_zero ht]
    exact (completedGround hμ hR).net.mono (cap_wedge t θ)
  have hc (θ : ℝ) : Admits (completedGround hμ hR) x (tilted 0 t θ) :=
    Regular.between hv (hw θ)
      ((completedGround hμ hR).net.mono (cone_anti (tilted_le_vertical ht zero_le_one θ))) (hu θ)
  exact ⟨hc,cap_integrable ht hv hc hi (fun θ => Regular.mono (hc θ) (hw θ) (hu θ))⟩

theorem cap_period (x : GNS.space R) (t : ℝ) :
    Function.Periodic (fun θ => reading (completedGround hμ hR) x (tilted 0 t θ)) (2*π) := by
  intro θ
  have he : tilted 0 t (θ + 2*π) = tilted 0 t θ := by
    funext y
    simp only [tilted,Real.cos_add_two_pi,Real.sin_add_two_pi]
  exact congrArg (reading (completedGround hμ hR) x) he

variable {ρ L : ℝ}

theorem endpoints (hρ : 0 < ρ) (hL : 0 ≤ L) (hr : 2*ρ ≤ L) :
    PhysicalEnds hμ hR hL ρ := by
  intro τ hτ A hA
  let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
  let b := (⟪ξ,energy (GNS.timeGroup R Diamond.time) ξ⟫_ℂ).re/2
  let q (s : ℝ) := mean (charge hμ hR ξ s)
  refine ⟨b,q,fun s => div_nonneg (integral_nonneg (charge_nonneg hμ hR ξ s)) turn_pos.le,?_⟩
  intro T
  have ha := admits_constant hμ hR hρ hτ hA T
  refine ⟨shiftVector R T ξ,pastVector R T ξ,⟨fun c hc => (ha c hc).1,?_⟩,
    ⟨fun c hc => (ha c hc).2,?_⟩⟩
  · intro s hs
    have ht := hL.trans_lt hs
    obtain ⟨hv,he⟩ := shift_axis hμ hR hL hr hτ hA T hs
    have hw := fun θ => (shift_wedge hμ hR hρ hτ hA T s 0 θ).1
    obtain ⟨hi,hm⟩ := shift_wedge_mean hμ hR hρ hτ hA T s 0
    obtain ⟨hc,hc'⟩ := cap_control hμ hR ht hv hw hi
    exact ⟨hv,he,hc,capSide_of_mean ht hv hc hc' (mean_of_gap ht hi hm hc'
      (fun θ => forward_gap hμ hR T θ ht (hw θ) (hc θ)))⟩
  · intro s hs
    have ht := hL.trans_lt hs
    obtain ⟨hv,he⟩ := past_axis hμ hR hL hr hτ hA T hs
    have hw := fun θ => (past_wedge hμ hR hρ hτ hA T s 0 θ).1
    obtain ⟨hi,hm⟩ := past_wedge_mean hμ hR hρ hτ hA T s 0
    obtain ⟨hc,hc'⟩ := cap_control hμ hR ht hv hw hi
    exact ⟨hv,he,hc,capSide_of_mean ht hv hc hc' (mean_of_gap_neg ht hi hm hc'
      (fun θ => reverse_gap hμ hR T θ ht (hw (-θ)) (hc (-θ)))
      (wedge_period hμ hR _ _ _) (cap_period hμ hR _ _))⟩

end UniqueCFT.Cap
end
