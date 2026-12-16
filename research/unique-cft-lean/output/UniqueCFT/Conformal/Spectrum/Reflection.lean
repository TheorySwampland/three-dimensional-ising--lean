module

public import UniqueCFT.Conformal.Spectrum.ReflectionWick
public import UniqueCFT.Field.Spectrum.Conjugation
public import UniqueCFT.Conformal.Diamond.NullFrame
public import UniqueCFT.Entropy.WordConjugation

/-! The canonical wedge antiunitary on the original real-word GNS space.
It fixes the vacuum and reflects fields and translations. The test list
retains its order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open scoped InnerProductSpace ComplexConjugate

variable (R : WightmanFamily 2)

theorem reflection_conjugating : (family R).Conjugating reflectionTest :=
  ⟨Edge.moment_reflection R,reflectionTest_twice⟩

def reflectionMap : space R ≃ₗᵢ⋆[ℂ] space R := (reflection_conjugating R).map

theorem reflectionMap_vector (u : List RealTest) :
    reflectionMap R (vector R u) = vector R (u.map reflectionTest) :=
  (reflection_conjugating R).map_vector u

@[simp] theorem reflectionMap_vacuum : reflectionMap R (vacuum R) = vacuum R :=
  reflectionMap_vector R []

@[simp] theorem reflectionMap_twice (x : space R) : reflectionMap R (reflectionMap R x) = x :=
  (reflection_conjugating R).map_twice x

theorem reflectionMap_inner (x y : space R) :
    ⟪reflectionMap R x,reflectionMap R y⟫_ℂ = ⟪y,x⟫_ℂ := by
  let _ : InnerProductSpace ℝ (space R) := InnerProductSpace.rclikeToReal ℂ _
  let J : space R →ₗᵢ[ℝ] space R :=
    { toFun := reflectionMap R
      map_add' := map_add _
      map_smul' := fun c x => by
        rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
        rfl
      norm_map' := (reflectionMap R).norm_map }
  have he (u v : space R) : (⟪reflectionMap R u, reflectionMap R v⟫_ℂ).re = (⟪v,u⟫_ℂ).re :=
    (J.inner_map_map u v).trans (real_inner_comm v u)
  apply Complex.ext
  · exact he _ _
  · have hi := he x (Complex.I • y)
    rw [map_smulₛₗ, inner_smul_right, inner_smul_left, Complex.conj_I,
      neg_mul, neg_mul, Complex.neg_re, Complex.neg_re, Complex.I_mul_re,
      Complex.I_mul_re, neg_neg, neg_neg] at hi
    exact hi

def wedgeConjugation : Entropy.PulseWord.Algebra.Conjugation (space R) :=
  ⟨reflectionMap R,reflectionMap_twice R,reflectionMap_inner R⟩

theorem nullFrame_reflection (x : Point 2) :
    Diamond.nullFrame (reflection x) = Geometry.Wedge.reflect (Diamond.nullFrame x) := by
  ext <;> simp [Diamond.nullFrame, Geometry.Wedge.reflect, Geometry.Wedge.ofSpaceTime,
    reflection] <;> ring

theorem reflectionTest_shift (x : Point 2) :
    reflectionTest ∘ shift x = shift (reflection x) ∘ reflectionTest := by
  funext f
  apply SchwartzMap.ext
  intro y
  rw [Function.comp_apply, Function.comp_apply, reflectionTest_apply, shift_apply, shift_apply,
    reflectionTest_apply]
  apply congrArg f
  have hs (v w : Point 2) : reflection (v-w) = reflection v - reflection w := by
    simp only [← Edge.signed_real, map_sub]
  rw [hs, reflection_twice]

theorem reflectionMap_translation (a : Point 2) (x : space R) :
    reflectionMap R (translation R a x) = translation R (reflection a) (reflectionMap R x) := by
  refine (family R).dense_lift.induction ?_ (isClosed_eq
    ((reflectionMap R).continuous.comp (translation R a).continuous)
    ((translation R (reflection a)).continuous.comp (reflectionMap R).continuous)) x
  rintro _ ⟨p,rfl⟩
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | single u c =>
    rw [Family.lift_single]
    change reflectionMap R (translation R a (c • vector R u)) =
      translation R (reflection a) (reflectionMap R (c • vector R u))
    simp only [map_smul, map_smulₛₗ, translation_vector, reflectionMap_vector, List.map_map,
      reflectionTest_shift]

end UniqueCFT.GNS.Spectrum
end
