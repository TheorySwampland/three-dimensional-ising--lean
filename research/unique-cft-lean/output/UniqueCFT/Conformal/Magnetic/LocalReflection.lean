module

public import UniqueCFT.Conformal.Magnetic.LocalFlow
public import UniqueCFT.Entropy.WordConjugation
public import UniqueCFT.Analysis.Modular.Invariant

/-! An antiunitary involution interchanging two standard algebras
fixes their common vacuum and reverses the modular parameter.
The argument transports the real graph projections and uses the
symplectic complement for the sign in the functional calculus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Entropy.PulseWord.Algebra UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Complex ClosedSubmodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : Conjugation E)

def reflectionReal : E →L[ℝ] E where
  toFun := J.act
  map_add' := J.act.map_add
  map_smul' c x := by
    change J.act (c • x) = c • J.act x
    rw [← Complex.coe_smul, J.act.map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
  cont := J.act.continuous

theorem reflectionReal_apply (x : E) : reflectionReal J x = J.act x := rfl

variable [CompleteSpace E]
    {K L : ClosedSubmodule ℝ E} {S T : StandardSubspace E}
    {Ω : E} {M N : VonNeumannAlgebra E}

private theorem reflection_proj (h : ∀ x, x ∈ K ↔ J.act x ∈ L) (x : E) :
    J.act (proj K x) = proj L (J.act x) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((h _).mp (proj_mem _ _))
  intro v hv
  obtain ⟨w, rfl⟩ := J.act.surjective v
  rw [← map_sub, inner_real_eq_re_inner, J.inner_eq, ← inner_real_eq_re_inner, real_inner_comm]
  exact Submodule.starProjection_inner_eq_zero x w (show w ∈ K.toSubmodule from (h w).mpr hv)

omit [CompleteSpace E] in
private theorem reflection_mulI (h : ∀ x, x ∈ K ↔ J.act x ∈ L) (y : E) :
    y ∈ K.mulI ↔ J.act y ∈ L.mulI := by
  rw [mem_mulI_iff, mem_mulI_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨-(J.act z), L.neg_mem ((h _).mp hz), ?_⟩
    rw [J.act.map_smulₛₗ, Complex.conj_I, neg_smul, smul_neg]
  · rintro ⟨z, hz, he⟩
    refine ⟨-(J.act z), K.neg_mem ((h _).mpr (by rw [J.twice]; exact hz)), ?_⟩
    apply J.act.injective
    rw [J.act.map_smulₛₗ, Complex.conj_I, neg_smul, map_neg, J.twice, smul_neg, neg_neg]
    exact he

theorem reflection_transform
    (h : ∀ x, x ∈ S.toClosedSubmodule ↔ J.act x ∈ T.toClosedSubmodule)
    (x : E) : J.act (transform S x) = transform T (J.act x) := by
  rw [transform_apply, transform_apply, ← Complex.coe_smul, J.act.map_smulₛₗ,
    Complex.conj_ofReal, Complex.coe_smul, map_add, reflection_proj J h,
    reflection_proj J (reflection_mulI J h)]

theorem reflection_motion
    (h : ∀ x, x ∈ S.toClosedSubmodule ↔ J.act x ∈ T.toClosedSubmodule)
    (t : ℝ) (x : E) : J.act (motion S t x) = motion T (-t) (J.act x) := by
  rw [← motion_complement]
  apply intertwine_motion (S := S) (T := T.symplComp) (B := reflectionReal J)
  intro n y
  change J.act (I • generator S n y) = I • generator T.symplComp n (J.act y)
  rw [J.act.map_smulₛₗ, Complex.conj_I, neg_smul, generator_complement,
    neg_apply, smul_neg]
  exact congrArg (fun z : E => -(I • z))
    (intertwine_cfc (S := S) (T := T) (B := reflectionReal J)
      (reflection_transform J h) (frequency_continuous n) y)

private theorem reflection_local_one (M : VonNeumannAlgebra E) (Ω : E) {x : E}
    (hx : x ∈ localSpace M Ω) : J.act x ∈ localSpace (J.image M) (J.act Ω) := by
  refine closure_minimal ?_ ((localSpace (J.image M) (J.act Ω)).isClosed.preimage
    J.act.continuous) hx
  rintro _ ⟨A,hA,ha,rfl⟩
  have hs : IsSelfAdjoint (J.push A) := by rw [IsSelfAdjoint, ← J.push_star, ha.star_eq]
  have he : J.push A (J.act Ω) = J.act (A Ω) := by rw [J.push_apply, J.twice]
  change J.act (A Ω) ∈ localSpace (J.image M) (J.act Ω)
  rw [← he]
  exact selfAdjoint_mem (J.push_mem_image hA) hs _

theorem reflection_local (hv : J.act Ω = Ω) (hm : J.image M = N) (x : E) :
    x ∈ localSpace M Ω ↔ J.act x ∈ localSpace N Ω := by
  constructor
  · intro hx
    simpa only [hm, hv] using reflection_local_one J M Ω hx
  · intro hx
    simpa only [← hm, J.image_twice, hv, J.twice] using reflection_local_one J N Ω hx

theorem localFlow_reflect {P Q : ℝ → VonNeumannAlgebra E} {h : ℝ}
    (hp : StandardAt (P h) Ω) (hq : StandardAt (Q h) Ω)
    (hv : J.act Ω = Ω) (hm : J.image (P h) = Q h) (t : ℝ) (x : E) :
    J.act (localFlow Ω P h t x) = localFlow Ω Q h (-t) (J.act x) := by
  rw [localFlow_eq hp, localFlow_eq hq]
  exact reflection_motion J (S := standard hp.1 hp.2) (T := standard hq.1 hq.2)
    (reflection_local J hv hm) t x

end UniqueCFT.Magnetic
end
