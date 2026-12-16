module

public import UniqueCFT.Conformal.Sector.Reading
public import UniqueCFT.Entropy.WordConjugation
import UniqueCFT.Analysis.Modular.Logarithm.Score

/-! The diagonal resolvent score uses only real inner products. It is
unchanged by simultaneous antiunitary transport of a probe and algebra,
including the logarithmic domain and the value of the scalar reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Geometry.Wedge Filter Set
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N : VonNeumannAlgebra H} {G : Ground H} (K : Kinematics G)
    {f : Profile} {a t r : ℝ}

open PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular.Logarithm MeasureTheory

private theorem cyclic_push (h : Cyclic M Ω) (J : Conjugation H) (hj : J.act Ω = Ω)
    (hc : ∀ X ∈ M, J.push X ∈ N) : Cyclic N Ω := by
  intro x
  obtain ⟨y,rfl⟩ := J.act.surjective x
  refine (isClosed_closure.preimage J.act.continuous).closure_subset_iff.mpr ?_ (h y)
  rintro _ ⟨X,rfl⟩
  apply subset_closure
  exact ⟨⟨_,hc X.val X.property⟩,by
    change J.push X.val Ω = J.act (X.val Ω)
    rw [J.push_apply,hj]⟩

theorem antiunitary_standard (h : StandardAt M Ω) (J : Conjugation H) (hj : J.act Ω = Ω) :
    StandardAt (J.image M) Ω := by
  refine ⟨cyclic_push h.1 J hj (fun _ hX => J.push_mem_image hX),cyclic_push h.2 J hj ?_⟩
  intro X hX
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro Y hY
  have he := VonNeumannAlgebra.mem_commutant_iff.mp hX _ (J.mem_image.mp hY)
  simpa only [J.push_twice] using J.push_commute he

theorem antiunitary_gap (h : StandardAt M Ω) (J : Conjugation H) (hj : J.act Ω = Ω)
    (k : StandardAt (J.image M) Ω) (x : H) :
    EqOn (gap (standard k.1 k.2) (J.act x)) (gap (standard h.1 h.2) x) (Ioi 0) := by
  intro t ht
  rw [gap,gap,J.act.norm_map,resValue_eq k.1 k.2 _ ht,resValue_eq h.1 h.2 _ ht]
  let swap (X : ↥M) : ↥(J.image M) := ⟨J.push X.val,J.push_mem_image X.property⟩
  have hs : Function.Surjective swap := fun Y =>
    ⟨⟨J.push Y.val,J.mem_image.mp Y.property⟩,Subtype.ext (J.push_twice Y.val)⟩
  rw [← hs.iSup_comp (fun Y : ↥(J.image M) =>
    2 * (⟪J.act x,Y.val Ω⟫_ℂ).re - (t * ‖Y.val Ω‖ ^ 2 + ‖star Y.val Ω‖ ^ 2))]
  congr 1
  apply iSup_congr
  intro X
  dsimp only [swap]
  rw [← J.push_star,J.push_apply,J.push_apply,hj,J.inner_eq,J.act.norm_map,J.act.norm_map,
    ← Complex.conj_re ⟪X.val Ω,x⟫_ℂ,inner_conj_symm]

theorem Regular.antiunitary (h : Regular Ω ξ M) (J : Conjugation H) (hj : J.act Ω = Ω) :
    Regular Ω (J.act ξ) (J.image M) := by
  have k := antiunitary_standard h.standardAt J hj
  exact ⟨k,h.finite.congr_fun (antiunitary_gap h.standardAt J hj k ξ).symm measurableSet_Ioi⟩

theorem Regular.antiunitary_value (h : Regular Ω ξ M) (J : Conjugation H) (hj : J.act Ω = Ω) :
    value Ω (J.act ξ) (J.image M) = value Ω ξ M := by
  have k := antiunitary_standard h.standardAt J hj
  rw [value_eq k,value_eq h.standardAt]
  exact congrArg (· / _) (setIntegral_congr_fun measurableSet_Ioi
    (antiunitary_gap h.standardAt J hj k ξ))

theorem Regular.antiunitary_pull (J : Conjugation H) (hj : J.act Ω = Ω)
    (h : Regular Ω (J.act ξ) (J.image M)) : Regular Ω ξ M := by
  have he := h.antiunitary J hj
  rwa [J.twice,J.image_twice] at he

end UniqueCFT.Entropy.Sector
end
