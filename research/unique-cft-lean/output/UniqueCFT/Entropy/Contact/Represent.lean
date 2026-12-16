module

public import UniqueCFT.Entropy.Contact.Triple
public import UniqueCFT.Entropy.Planar.Equivalence

/-! Transport of test data across unitarily equivalent Hilbert spaces.
The joint and reference comparisons use the same matrices in both
realizations of the net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Planar PulseWord.Algebra Set
open scoped TensorProduct Matrix.Norms.L2Operator

variable {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Ω : H} {A B : VonNeumannAlgebra H}

namespace PulseWord.Algebra.Trial

def transport (u : Trial A B) (e : H ≃ₗᵢ[ℂ] K) : Trial (represent e A) (represent e B) where
  n := u.n
  left i := e.conjStarAlgEquiv (u.left i)
  right i := e.conjStarAlgEquiv (u.right i)
  mem_left i := represent_mem e (u.mem_left i)
  mem_right i := represent_mem e (u.mem_right i)

theorem transport_joint (u : Trial A B) (e : H ≃ₗᵢ[ℂ] K) (Ω : H) :
    (u.transport e).joint (e Ω) = e (u.joint Ω) := by
  simp only [joint,transport,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,map_sum]
  rfl

theorem transport_reference (u : Trial A B) (e : H ≃ₗᵢ[ℂ] K) (Ω : H) :
    (u.transport e).reference (e Ω) = TensorProduct.congrIsometry e e (u.reference Ω) := by
  simp only [reference,transport,← map_star,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,map_sum]
  rfl

end PulseWord.Algebra.Trial

namespace Kosaki

variable (e : H ≃ₗᵢ[ℂ] K)
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    {ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ} {r d s : ℝ}

theorem trialSet_subset_represent (Ω : H) (A B : VonNeumannAlgebra H) :
    trialSet Ω A B ⊆ trialSet (e Ω) (represent e A) (represent e B) := by
  rintro _ ⟨u,rfl⟩
  exact ⟨u.transport e,by simp only [trialData, Trial.transport_joint, Trial.transport_reference,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map]⟩

theorem trialSet_represent (Ω : H) (A B : VonNeumannAlgebra H) :
    trialSet (e Ω) (represent e A) (represent e B) = trialSet Ω A B := by
  refine Subset.antisymm ?_ (trialSet_subset_represent e Ω A B)
  simpa only [represent_symm,e.symm_apply_apply] using
    trialSet_subset_represent e.symm (e Ω) (represent e A) (represent e B)

theorem InnerTrials.transport (h : InnerTrials ρ Ω A B) :
    InnerTrials ρ (e Ω) (represent e A) (represent e B) := by
  apply innerTrials_of_data
  rw [trialSet_represent]
  exact fun _ => h.data

theorem TrialClosure.transport (h : TrialClosure Ω A B r d s) :
    TrialClosure (e Ω) (represent e A) (represent e B) r d s := by
  obtain ⟨u,h₁,h₂,h₃⟩ := h
  refine ⟨fun n => (u n).transport e, ?_, ?_, ?_⟩
  · simpa only [Trial.transport_joint, LinearIsometryEquiv.inner_map_map] using h₁
  · simpa only [Trial.transport_joint,LinearIsometryEquiv.norm_map] using h₂
  · simpa only [Trial.transport_reference,LinearIsometryEquiv.norm_map] using h₃

variable [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]

theorem OuterTrials.transport (h : OuterTrials ρ Ω A B) :
    OuterTrials ρ (e Ω) (represent e A) (represent e B) := by
  intro X hX φ hφ
  obtain ⟨ψ,hψ,r,d,s,he,hl⟩ := h X hX φ hφ
  exact ⟨ψ,hψ,r,d,s,he,hl.transport e⟩

end Kosaki
end UniqueCFT.Entropy
end
