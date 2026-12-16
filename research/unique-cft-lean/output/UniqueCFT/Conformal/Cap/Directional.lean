module

public import UniqueCFT.Conformal.Cap.Frame
public import UniqueCFT.Conformal.Cap.Gap
public import UniqueCFT.Conformal.Cap.WedgeVector
public import UniqueCFT.Conformal.Cap.Angular

/-! One physical directional charge works at both endpoints. A time
shift and a spatial rotation move the standard parabolic cut to the
desired region. The opposite endpoint uses the reflected cut in
the very same frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open UniqueCFT.Geometry Geometry.Wedge Geometry.Sector GNS.Spectrum Entropy.Sector
open Geometry.Cone (tilted vertical)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

abbrev readAt (x : GNS.space R) (S : Set Point) :=
  value (GNS.vacuum R) x ((completedGround hμ hR).net.alg S)

abbrev finiteAt (x : GNS.space R) (S : Set Point) :=
  Regular (GNS.vacuum R) x ((completedGround hμ hR).net.alg S)

def charge (ξ : GNS.space R) (s θ : ℝ) : ℝ :=
  capCharge (completedKinematics hμ hR) (frameVector R s θ ξ)

theorem charge_nonneg (ξ : GNS.space R) (s θ : ℝ) : 0 ≤ charge hμ hR ξ s θ :=
  capCharge_nonneg _ _

variable {ξ : GNS.space R} {t : ℝ}

theorem forward_frame (T t θ : ℝ) (S : Set Point)
    (h : finiteAt hμ hR (shiftVector R T ξ) (domain t θ S)) :
    finiteAt hμ hR (frameVector R (T+t) θ ξ) S ∧
      readAt hμ hR (shiftVector R T ξ) (domain t θ S) =
        readAt hμ hR (frameVector R (T+t) θ ξ) S := by
  unfold finiteAt at h
  rw [← frame_shift R T t θ ξ,← frame_image] at h
  have hg := h.pull (frame_fixed R t θ)
  have he := hg.unitary_value (frame R t θ) (frame_fixed R t θ)
  rw [frame_shift,frame_image] at he
  exact ⟨hg,he⟩

theorem reverse_frame (T t θ : ℝ) (S : Set Point)
    (h : finiteAt hμ hR (pastVector R T ξ) (domain t (-θ) S)) :
    finiteAt hμ hR (frameVector R (T-t) θ ξ) (reflect ⁻¹' S) ∧
      readAt hμ hR (pastVector R T ξ) (domain t (-θ) S) =
        readAt hμ hR (frameVector R (T-t) θ ξ) (reflect ⁻¹' S) := by
  have hj : (wedgeConjugation R).act (GNS.vacuum R) = GNS.vacuum R :=
    reflectionMap_vacuum _
  have hm := h.antiunitary (wedgeConjugation R) hj
  have he := h.antiunitary_value (wedgeConjugation R) hj
  rw [pastVector,(wedgeConjugation R).twice,mirror_region,← domain_reflect] at hm he
  obtain ⟨hg,hg'⟩ := forward_frame hμ hR T (-t) θ (reflect ⁻¹' S) hm
  rw [sub_eq_add_neg]
  exact ⟨hg,he.symm.trans hg'⟩

theorem forward_gap (T θ : ℝ) (ht : 0 < t)
    (hw : Regular (GNS.vacuum R) (shiftVector R T ξ) (face hμ hR t 0 θ))
    (hc : Admits (completedGround hμ hR) (shiftVector R T ξ) (tilted 0 t θ)) :
    t * (wedgeValue hμ hR (shiftVector R T ξ) t 0 θ -
      reading (completedGround hμ hR) (shiftVector R T ξ) (tilted 0 t θ)) =
      charge hμ hR ξ (T+t) θ := by
  obtain ⟨h₁,h₁'⟩ := forward_frame hμ hR T t θ (region (const (-t)))
    (ξ := ξ) (by rw [flat_domain]; exact hw)
  obtain ⟨h₂,h₂'⟩ := forward_frame hμ hR T t θ (region (const (-t)+quad t⁻¹))
    (ξ := ξ) (by rw [curved_domain ht,← tilted_zero ht]; exact hc)
  rw [flat_domain] at h₁'
  rw [curved_domain ht,← tilted_zero ht] at h₂'
  exact (congrArg (fun a : ℝ => t * a) (congrArg₂ (· - ·) h₁' h₂')).trans
    (cap_charge_eq (completedKinematics hμ hR) (-t) ht h₁ h₂)

theorem reverse_gap (T θ : ℝ) (ht : 0 < t)
    (hw : Regular (GNS.vacuum R) (pastVector R T ξ) (face hμ hR t 0 (-θ)))
    (hc : Admits (completedGround hμ hR) (pastVector R T ξ) (tilted 0 t (-θ))) :
    t * (wedgeValue hμ hR (pastVector R T ξ) t 0 (-θ) -
      reading (completedGround hμ hR) (pastVector R T ξ) (tilted 0 t (-θ))) =
      charge hμ hR ξ (T-t) θ := by
  obtain ⟨h₁,h₁'⟩ := reverse_frame hμ hR T t θ (region (const (-t)))
    (ξ := ξ) (by rw [flat_domain]; exact hw)
  obtain ⟨h₂,h₂'⟩ := reverse_frame hμ hR T t θ (region (const (-t)+quad t⁻¹))
    (ξ := ξ) (by rw [curved_domain ht,← tilted_zero ht]; exact hc)
  rw [flat_domain] at h₁'
  rw [curved_domain ht,← tilted_zero ht] at h₂'
  exact (congrArg (fun a : ℝ => t * a) (congrArg₂ (· - ·) h₁' h₂')).trans
    (reflected_cap_charge_eq (completedKinematics hμ hR) (-t) ht h₁ h₂)

end UniqueCFT.Cap
end
