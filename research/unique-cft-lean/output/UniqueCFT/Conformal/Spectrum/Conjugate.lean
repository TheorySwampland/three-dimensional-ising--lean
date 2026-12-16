module

public import UniqueCFT.Conformal.Spectrum.Transport
public import UniqueCFT.Entropy.WordConjugation

/-! Lift the null rotations, boosts and geometric reflection to the
completed net. The covariance hypotheses concern only open sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Completion

open Geometry.Wedge Entropy.PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {u : Motion H}

def nullChange (a b c : ℝ) : Point ≃ₜ Point where
  toFun := nullMove a b c
  invFun := nullMove (-a) (-b) (2*b*a-c)
  left_inv := fun p => by
    rw [nullMove_comp,neg_add_cancel,neg_add_cancel,show 2*b*a-c+c+2*(-b)*a = 0 by ring]
    simp [nullMove]
  right_inv := fun p => by
    rw [nullMove_comp,add_neg_cancel,add_neg_cancel,show c+(2*b*a-c)+2*b*(-a) = 0 by ring]
    simp [nullMove]
  continuous_toFun := by unfold nullMove; fun_prop
  continuous_invFun := by unfold nullMove; fun_prop

theorem null_conjugate (a b c : ℝ) (hu : ∀ S, IsOpen S →
    conjugate u (N.alg S) = N.alg (nullMove a b c '' S)) (S : Set Point) :
    conjugate u ((net N).alg S) = (net N).alg (nullMove a b c '' S) :=
  conjugate_net (e := nullChange a b c) (fun p q => (nullMove_spacelike a b c p q).symm) hu S

def boostChange {r : ℝ} (hr : 0 < r) : Point ≃ₜ Point where
  toFun := boost r
  invFun := boost r⁻¹
  left_inv := boost_inv hr
  right_inv p := by simpa using boost_inv (inv_pos.mpr hr) p
  continuous_toFun := continuous_boost r
  continuous_invFun := continuous_boost r⁻¹

theorem boost_space {r : ℝ} (hr : 0 < r) (p q : Point) :
    spacelike p q ↔ spacelike (boost r p) (boost r q) := by
  simp only [spacelike,boost,← sub_div,← mul_sub]
  rw [← mul_assoc,div_mul_cancel₀ _ hr.ne']

theorem boost_conjugate {r : ℝ} (hr : 0 < r) (hu : ∀ S, IsOpen S →
    conjugate u (N.alg S) = N.alg (boost r '' S)) (S : Set Point) :
    conjugate u ((net N).alg S) = (net N).alg (boost r '' S) :=
  conjugate_net (e := boostChange hr) (boost_space hr) hu S

def antiOrder (J : Conjugation H) : VonNeumannAlgebra H ≃o VonNeumannAlgebra H where
  toFun := J.image
  invFun := J.image
  left_inv := J.image_twice
  right_inv := J.image_twice
  map_rel_iff' := by
    intro A B
    change J.image A ≤ J.image B ↔ A ≤ B
    refine ⟨fun h => ?_,fun h => J.image_mono h⟩
    simpa only [J.image_twice] using J.image_mono h

theorem anti_commute (J : Conjugation H) (A : VonNeumannAlgebra H) :
    J.image A.commutant = (J.image A).commutant := by
  apply VonNeumannAlgebra.ext
  intro T
  rw [J.mem_image,VonNeumannAlgebra.mem_commutant_iff,
    VonNeumannAlgebra.mem_commutant_iff]
  constructor
  · intro h B hb
    simpa only [J.push_twice] using J.push_commute (h _ (J.mem_image.mp hb))
  · intro h B hb
    simpa only [J.push_twice] using J.push_commute (h _ (J.push_mem_image hb))

def reflectionChange : Point ≃ₜ Point where
  toFun := reflect
  invFun := reflect
  left_inv := fun p => by simp [reflect]
  right_inv := fun p => by simp [reflect]
  continuous_toFun := by unfold reflect; fun_prop
  continuous_invFun := by unfold reflect; fun_prop

theorem anti_image {J : Conjugation H} (hj : ∀ S, IsOpen S →
    J.image (N.alg S) = N.alg (reflect ⁻¹' S)) (S : Set Point) :
    J.image ((net N).alg S) = (net N).alg (reflect ⁻¹' S) := by
  have he (T : Set Point) : reflectionChange '' T = reflect ⁻¹' T :=
    reflectionChange.image_eq_preimage_symm T
  have hs : Symmetry N (antiOrder J) reflectionChange := by
    refine ⟨anti_commute J,?_,fun T ho => (hj T ho).trans (congrArg N.alg (he T).symm)⟩
    intro p q
    change spacelike p q ↔ spacelike (reflect p) (reflect q)
    unfold spacelike reflect
    dsimp only
    constructor <;> intro h <;> linarith
  exact (hs.net_image S).trans (congrArg _ (he S))

end UniqueCFT.GNS.Spectrum.Completion
end
