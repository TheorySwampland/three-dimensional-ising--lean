module

public import UniqueCFT.Conformal.Cap.Shift
public import UniqueCFT.Conformal.Cap.Wedge
public import UniqueCFT.Conformal.Cap.WedgeTurn
import Mathlib.Tactic.Ring

/-! The probe in either endpoint frame sees the corresponding displaced
physical wedge. Reflection interchanges the thresholds and reverses the
angle around the transverse axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Geometry Geometry.Sector GNS.Spectrum Diamond.Future Entropy.Sector Set
open scoped Real

theorem wedge_reflection (s b θ : ℝ) :
    Wedge.reflect ⁻¹' wedge s b θ = wedge (-b) (-s) (π-θ) := by
  ext p
  have hu : projection (π-θ) p = -projection (θ+π) (Wedge.reflect p) := by
    simp only [projection,RayCut.depth,Wedge.reflect,Real.cos_pi_sub,Real.sin_pi_sub,
      Real.cos_add_pi,Real.sin_add_pi]
    ring
  have hv : projection (π-θ+π) p = -projection θ (Wedge.reflect p) := by
    simp only [projection,RayCut.depth,Wedge.reflect,Real.cos_add_pi,Real.sin_add_pi,
      Real.cos_pi_sub,Real.sin_pi_sub]
    ring
  simp only [mem_preimage,wedge,mem_ofPred_eq,hu,hv,neg_lt_neg_iff,and_comm]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem mirror_face (s b θ : ℝ) :
    (wedgeConjugation R).image (face hμ hR s b θ) = face hμ hR (-b) (-s) (π-θ) := by
  rw [face,mirror_region,wedge_reflection]

theorem wedge_period (ξ : GNS.space R) (s b : ℝ) :
    Function.Periodic (wedgeValue hμ hR ξ s b) (2*π) := by
  intro θ
  unfold wedgeValue face
  rw [wedge_periodic s b θ]

variable {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : τ ∈ Ioc (0:ℝ) 1)
    {A : GNS.space R →L[ℂ] GNS.space R} (hA : A ∈ completed hμ hR (-ρ) (2*ρ))

include hρ hτ hA

theorem shift_wedge (T s b θ : ℝ) :
    let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
    Regular (GNS.vacuum R) (shiftVector R T ξ) (face hμ hR s b θ) ∧
      wedgeValue hμ hR (shiftVector R T ξ) s b θ = wedgeValue hμ hR ξ (s+T) (b+T) θ := by
  let U := GNS.translationUnitary R (T • Diamond.time)
  let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
  have hu : U (GNS.vacuum R) = GNS.vacuum R := GNS.translationUnitary_vacuum R _
  have h : Regular (GNS.vacuum R) (U (shiftVector R T ξ))
      (Wedge.conjugate U (face hμ hR s b θ)) := by
    unfold U
    rw [shiftVector_apply,face_time]
    exact wedge_regular hμ hR hρ hτ hA _ _ _
  have k := h.pull hu
  have he := k.unitary_value U hu
  unfold U at he
  rw [shiftVector_apply,face_time] at he
  exact ⟨k,he.symm⟩

theorem past_wedge (T s b θ : ℝ) :
    let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
    Regular (GNS.vacuum R) (pastVector R T ξ) (face hμ hR s b θ) ∧
      wedgeValue hμ hR (pastVector R T ξ) s b θ = wedgeValue hμ hR ξ (-b+T) (-s+T) (π-θ) := by
  let J := wedgeConjugation R
  let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
  have hj : J.act (GNS.vacuum R) = GNS.vacuum R := reflectionMap_vacuum _
  obtain ⟨hh,he⟩ := shift_wedge hμ hR hρ hτ hA T (-b) (-s) (π-θ)
  have h : Regular (GNS.vacuum R) (J.act (J.act (shiftVector R T ξ)))
      (J.image (face hμ hR s b θ)) := by
    rw [J.twice]
    unfold J
    rw [mirror_face]
    exact hh
  have k := Regular.antiunitary_pull J hj h
  have hk := k.antiunitary_value J hj
  rw [J.twice] at hk
  unfold J at hk
  rw [mirror_face] at hk
  exact ⟨k,hk.symm.trans he⟩

end UniqueCFT.Cap
end
