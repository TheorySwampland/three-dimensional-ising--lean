module

public import UniqueCFT.Geometry.Wedge.Conjugate
public import UniqueCFT.Entropy.Contact.Gain

/-! Unitary covariance of the variational readings and full inclusion
increment. The unitary acts on both copies of a product trial. No
invariance assumption about a relative-entropy functional is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge MeasureTheory Set
open scoped TensorProduct ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q A B X : VonNeumannAlgebra H} {t : ℝ}

theorem conjugate_mem (u : Motion H) {a : H →L[ℂ] H} (ha : a ∈ A) :
    u.conjStarAlgEquiv a ∈ conjugate u A := by
  rwa [mem_conjugate,StarAlgEquiv.symm_apply_apply]

/-- The algebra equivalence for a spatial unitary. -/
def conjugateEquiv (u : Motion H) (A : VonNeumannAlgebra H) :
    A.toStarSubalgebra ≃⋆ₐ[ℂ] (conjugate u A).toStarSubalgebra where
  toFun a := ⟨u.conjStarAlgEquiv a.val,conjugate_mem u a.property⟩
  invFun a := ⟨u.conjStarAlgEquiv.symm a.val,mem_conjugate.mp a.property⟩
  left_inv a := Subtype.ext (u.conjStarAlgEquiv.symm_apply_apply a.val)
  right_inv a := Subtype.ext (u.conjStarAlgEquiv.apply_symm_apply a.val)
  map_add' a b := Subtype.ext (map_add u.conjStarAlgEquiv a.val b.val)
  map_mul' a b := Subtype.ext (map_mul u.conjStarAlgEquiv a.val b.val)
  map_star' a := Subtype.ext (map_star u.conjStarAlgEquiv a.val)
  map_smul' z a := Subtype.ext (map_smul u.conjStarAlgEquiv z a.val)

theorem Factor.conjugate (ha : Factor A) (u : Motion H) : Factor (Geometry.Wedge.conjugate u A) := by
  obtain ⟨n,hn,⟨e⟩⟩ := ha
  exact ⟨n,hn,⟨e.trans (conjugateEquiv u A)⟩⟩

theorem conjugate_join (u : Motion H) (A B : VonNeumannAlgebra H) :
    conjugate u (join A B) = join (conjugate u A) (conjugate u B) := by
  apply le_antisymm
  · rw [conjugate_le,join_le,← conjugate_le,← conjugate_le]
    exact ⟨le_join_left _ _,le_join_right _ _⟩
  · exact join_le.mpr ⟨conjugate_mono u (le_join_left _ _),conjugate_mono u (le_join_right _ _)⟩

theorem Apart.conjugate (ha : Apart A B) (u : Motion H) :
    Apart (Geometry.Wedge.conjugate u A) (Geometry.Wedge.conjugate u B) := by
  rw [Apart,conjugate_commutant]
  exact conjugate_mono u ha

namespace Trial

/-- Apply a unitary to every operator of a finite product trial. -/
def move (v : Trial A B) (u : Motion H) : Trial (conjugate u A) (conjugate u B) where
  n := v.n
  left i := u.conjStarAlgEquiv (v.left i)
  right i := u.conjStarAlgEquiv (v.right i)
  mem_left i := conjugate_mem u (v.mem_left i)
  mem_right i := conjugate_mem u (v.mem_right i)

theorem move_joint (v : Trial A B) (u : Motion H) (Ω : H) :
    (v.move u).joint (u Ω) = u (v.joint Ω) := by
  simp only [joint,move,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,map_sum]
  rfl

theorem move_reference (v : Trial A B) (u : Motion H) (Ω : H) :
    (v.move u).reference (u Ω) = TensorProduct.congrIsometry u u (v.reference Ω) := by
  simp only [reference,move,← map_star,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,map_sum]
  rfl

theorem move_linear (v : Trial A B) (u : Motion H) (Ω : H) :
    inner ℂ (u Ω) ((v.move u).joint (u Ω)) = inner ℂ Ω (v.joint Ω) := by
  rw [move_joint,u.inner_map_map]

theorem move_objective (v : Trial A B) (u : Motion H) (Ω : H) (t : ℝ) :
    (v.move u).objective (u Ω) t = v.objective Ω t := by
  rw [objective,move_linear,move_joint,move_reference,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map,objective]

end Trial

theorem resolvent_le_conjugate (u : Motion H) (hΩ : ‖Ω‖ = 1)
    (A B : VonNeumannAlgebra H) (ht : 0 < t) :
    resolvent Ω A B t ≤ resolvent (u Ω) (conjugate u A) (conjugate u B) t := by
  apply ciSup_le
  intro v
  rw [← v.move_objective u]
  exact (v.move u).le_resolvent (by rwa [LinearIsometryEquiv.norm_map]) ht

theorem resolvent_conjugate (u : Motion H) (hΩ : ‖Ω‖ = 1)
    (A B : VonNeumannAlgebra H) (ht : 0 < t) :
    resolvent (u Ω) (conjugate u A) (conjugate u B) t = resolvent Ω A B t := by
  refine le_antisymm ?_ (resolvent_le_conjugate u hΩ A B ht)
  have hi := resolvent_le_conjugate u⁻¹ (Ω := u Ω) (by rwa [LinearIsometryEquiv.norm_map])
    (conjugate u A) (conjugate u B) ht
  rwa [conjugate_inv,conjugate_inv,show (u⁻¹ : Motion H) (u Ω) = Ω from u.symm_apply_apply _] at hi

theorem mutualInfo_conjugate (u : Motion H) (hΩ : ‖Ω‖ = 1)
    (A B : VonNeumannAlgebra H) :
    mutualInfo (u Ω) (conjugate u A) (conjugate u B) = mutualInfo Ω A B := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact congrArg (fun x => x - 1/(1+t)) (resolvent_conjugate u hΩ A B ht)

theorem chargeAt_le_conjugate (u : Motion H) (hΩ : ‖Ω‖ = 1)
    (P Q X : VonNeumannAlgebra H) :
    chargeAt Ω P Q X ≤ chargeAt (u Ω) (conjugate u P) (conjugate u Q) (conjugate u X) := by
  apply chargeAt_le
  intro A ha hx
  apply le_trans _ (change_le (ha.conjugate u) (conjugate_mono u hx) _ _ _)
  rw [change,change,mutualInfo_conjugate u hΩ,mutualInfo_conjugate u hΩ]

theorem chargeAt_conjugate (u : Motion H) (hΩ : ‖Ω‖ = 1)
    (P Q X : VonNeumannAlgebra H) :
    chargeAt (u Ω) (conjugate u P) (conjugate u Q) (conjugate u X) = chargeAt Ω P Q X := by
  refine le_antisymm ?_ (chargeAt_le_conjugate u hΩ P Q X)
  have hi := chargeAt_le_conjugate u⁻¹ (Ω := u Ω) (by rwa [LinearIsometryEquiv.norm_map])
    (conjugate u P) (conjugate u Q) (conjugate u X)
  rwa [conjugate_inv,conjugate_inv,conjugate_inv,show (u⁻¹ : Motion H) (u Ω) = Ω from u.symm_apply_apply _] at hi

end UniqueCFT.Entropy.PulseWord.Algebra
end
