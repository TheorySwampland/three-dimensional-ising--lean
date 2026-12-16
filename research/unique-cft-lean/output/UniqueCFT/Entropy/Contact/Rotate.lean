module

public import UniqueCFT.Entropy.Contact.Motion
public import UniqueCFT.Entropy.Kosaki.TrialLimit

/-! Transfer of the inner and outer trial criteria under spatial changes
of frame. Neither the finite matrices nor the pairing limits change. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Geometry.Wedge PulseWord.Algebra
open scoped Matrix.Norms.L2Operator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H}
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    {ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ} {r d s : ℝ}

theorem InnerTrials.of_conjugate (u : Motion H)
    (hi : InnerTrials ρ (u Ω) (conjugate u A) (conjugate u B)) :
    InnerTrials ρ Ω A B := by
  intro v
  obtain ⟨Y,Z,h₁,h₂,h₃⟩ := hi (v.move u)
  rw [v.move_linear] at h₁
  rw [v.move_joint,LinearIsometryEquiv.norm_map] at h₂
  rw [v.move_reference,LinearIsometryEquiv.norm_map] at h₃
  exact ⟨Y,Z,h₁,h₂,h₃⟩

theorem TrialClosure.conjugate (u : Motion H) (h : TrialClosure Ω A B r d s) :
    TrialClosure (u Ω) (Geometry.Wedge.conjugate u A) (Geometry.Wedge.conjugate u B) r d s := by
  obtain ⟨v,h₁,h₂,h₃⟩ := h
  refine ⟨fun n => (v n).move u, ?_, ?_, ?_⟩
  · simpa only [Trial.move_linear] using h₁
  · simpa only [Trial.move_joint,LinearIsometryEquiv.norm_map] using h₂
  · simpa only [Trial.move_reference,LinearIsometryEquiv.norm_map] using h₃

variable [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]

theorem OuterTrials.of_conjugate (u : Motion H)
    (ho : OuterTrials ρ (u Ω) (conjugate u A) (conjugate u B)) :
    OuterTrials ρ Ω A B := by
  intro X hX φ hφ
  obtain ⟨ψ,hψ,r,d,s,he,hl⟩ := ho X hX φ hφ
  refine ⟨ψ,hψ,r,d,s,he,?_⟩
  have ht := hl.conjugate u⁻¹
  rwa [conjugate_inv,conjugate_inv,show (u⁻¹ : Motion H) (u Ω) = Ω from u.symm_apply_apply _] at ht

end UniqueCFT.Entropy.Kosaki
end
