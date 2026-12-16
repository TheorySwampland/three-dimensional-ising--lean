module

public import UniqueCFT.Entropy.Contact.Represent
public import UniqueCFT.Entropy.Contact.Gain
public import UniqueCFT.Entropy.Planar.Representation

/-! Transport of the variational integral and the full extended
inclusion charge to an equivalent vacuum representation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Planar Kosaki MeasureTheory Set
open scoped ENNReal

variable {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Ω : H} {A B : VonNeumannAlgebra H} {t : ℝ}
    (e : H ≃ₗᵢ[ℂ] K) (hΩ : ‖Ω‖ = 1)

theorem Trial.transport_objective (v : Trial A B) (Ω : H) (t : ℝ) :
    (v.transport e).objective (e Ω) t = v.objective Ω t := by
  simp only [objective,transport_joint,transport_reference,LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.norm_map]

include hΩ

theorem resolvent_le_represent (A B : VonNeumannAlgebra H) (ht : 0 < t) :
    resolvent Ω A B t ≤ resolvent (e Ω) (represent e A) (represent e B) t := by
  apply ciSup_le
  intro v
  rw [← v.transport_objective e]
  exact (v.transport e).le_resolvent (by rwa [LinearIsometryEquiv.norm_map]) ht

theorem resolvent_represent (A B : VonNeumannAlgebra H) (ht : 0 < t) :
    resolvent (e Ω) (represent e A) (represent e B) t = resolvent Ω A B t := by
  refine le_antisymm ?_ (resolvent_le_represent e hΩ A B ht)
  have hi := resolvent_le_represent e.symm (Ω := e Ω) (by rwa [e.norm_map])
    (represent e A) (represent e B) ht
  rwa [represent_symm,represent_symm,e.symm_apply_apply] at hi

theorem mutualInfo_represent (A B : VonNeumannAlgebra H) :
    mutualInfo (e Ω) (represent e A) (represent e B) = mutualInfo Ω A B := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact congrArg (fun x => x - 1/(1+t)) (resolvent_represent e hΩ A B ht)

theorem FiniteInfo.transport (hf : FiniteInfo Ω A B) :
    FiniteInfo (e Ω) (represent e A) (represent e B) := by
  apply Integrable.congr hf
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact congrArg (fun x => x - 1/(1+t)) (resolvent_represent e hΩ A B ht).symm

theorem finiteInfo_represent (A B : VonNeumannAlgebra H) :
    FiniteInfo (e Ω) (represent e A) (represent e B) ↔ FiniteInfo Ω A B := by
  refine ⟨?_,FiniteInfo.transport e hΩ⟩
  intro h
  simpa only [represent_symm,e.symm_apply_apply] using
    h.transport e.symm (by rw [e.norm_map,hΩ])

theorem chargeAt_le_represent (P Q X : VonNeumannAlgebra H) :
    chargeAt Ω P Q X ≤ chargeAt (e Ω) (represent e P) (represent e Q) (represent e X) := by
  apply chargeAt_le
  intro A ha hx
  apply le_trans _ (change_le (represent_factor e ha) (represent_mono e hx) _ _ _)
  rw [change,change,mutualInfo_represent e hΩ,mutualInfo_represent e hΩ]

theorem chargeAt_represent (P Q X : VonNeumannAlgebra H) :
    chargeAt (e Ω) (represent e P) (represent e Q) (represent e X) = chargeAt Ω P Q X := by
  refine le_antisymm ?_ (chargeAt_le_represent e hΩ P Q X)
  have hi := chargeAt_le_represent e.symm (Ω := e Ω) (by rwa [e.norm_map])
    (represent e P) (represent e Q) (represent e X)
  rwa [represent_symm,represent_symm,represent_symm,e.symm_apply_apply] at hi

end UniqueCFT.Entropy.PulseWord.Algebra
end
