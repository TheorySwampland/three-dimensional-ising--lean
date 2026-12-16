module

public import UniqueCFT.Conformal.Spectrum.ReflectionTest
public import UniqueCFT.Field.Spectrum.Cone
import UniqueCFT.Conformal.Tube.Boundary
import Mathlib.Analysis.Calculus.FDeriv.Star

/-! The antilinear reflection of the absolute forward tube has
orthogonal spatial action on imaginary displacements. Conjugating the
kernel as well as its argument preserves holomorphy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction
open scoped ComplexConjugate Topology

variable {n : ℕ}

def imagSign : Sign := ![false,false,true]

theorem future_signed {x : Point 2} (hx : x ∈ openFutureCone 2) :
    signed imagSign x ∈ openFutureCone 2 := by
  refine ⟨by simpa [signed_apply,imagSign] using hx.1, ?_⟩
  simpa [square_eq, Fin.sum_univ_two, signed_apply, imagSign] using hx.2

theorem forward_signed {y : Config 2 n} (hy : ForwardDirection y) :
    ForwardDirection (joint imagSign n y) := by
  intro i
  have h := hy i
  dsimp only [joint_apply] at h ⊢
  split <;> rename_i hi
  · rw [ite_eq_left hi] at h
    simpa only [sub_zero] using future_signed h
  · rw [ite_eq_right hi] at h
    rw [← map_sub]
    exact future_signed h

def complexSigns (z : ComplexConfig 2 n) : ComplexConfig 2 n :=
  fun i j => if realSign j then -z i j else z i j

theorem differentiable_complexSigns :
    Differentiable ℂ (complexSigns (n := n)) := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro j
  fin_cases j <;> simp [complexSigns,realSign] <;> fun_prop

theorem tube_signed {z : ComplexConfig 2 n} (hz : z ∈ forwardTube 2 n) :
    complexSigns (star z) ∈ forwardTube 2 n := by
  change ForwardDirection (fun i j => (complexSigns (star z) i j).im)
  have he : (fun i j => (complexSigns (star z) i j).im) =
      joint imagSign n (fun i j => (z i j).im) := by
    funext i j
    fin_cases j <;> simp [complexSigns,realSign,imagSign,joint_apply,signed_apply]
  rw [he]
  exact forward_signed hz

def kernel (F : ComplexConfig 2 n → ℂ) (z : ComplexConfig 2 n) : ℂ :=
  conj (F (complexSigns (star z)))

theorem kernel_holomorphic {F : ComplexConfig 2 n → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 n)) :
    DifferentiableOn ℂ (kernel F) (forwardTube 2 n) := by
  intro z hz
  have hd : DifferentiableAt ℂ (F ∘ complexSigns) (star z) :=
    (hF.differentiableAt ((UniqueCFT.Tube.isOpen_tube n).mem_nhds (tube_signed hz))).comp _
      (differentiable_complexSigns _)
  have hh := hd.star_star
  rw [star_star] at hh
  exact hh.differentiableWithinAt

theorem signed_approach (x y : Config 2 n) (ε : ℝ) :
    complexSigns (star (approach x y ε)) =
      approach (joint realSign n x) (joint imagSign n y) ε := by
  funext i j
  fin_cases j <;>
    simp [complexSigns,realSign,imagSign,joint_apply,signed_apply,approach] <;> ring

theorem signed_wick (x : Config 2 n) :
    complexSigns (star (wickRotate x)) = wickRotate (joint spaceSign n x) := by
  funext i j
  fin_cases j <;>
    simp [complexSigns,realSign,spaceSign,joint_apply,signed_apply,wickRotate]

theorem reflected_integral (b : Sign) (f : Test 2 n) (G : Config 2 n → ℂ) :
    (∫ x, conj (G (joint b n x)) * f x) = conj (∫ x, G x * conjugateTest b f x) := by
  have hm : MeasurableEmbedding (joint b n) := (joint b n).toHomeomorph.measurableEmbedding
  rw [← (joint_volume b n).integral_comp hm (fun x => G x * conjugateTest b f x), ← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [conjugateTest_apply, joint_twice, map_mul, starRingEnd_self_apply]

theorem kernel_boundary {F : ComplexConfig 2 n → ℂ} {w : Test 2 n → ℂ}
    (hb : HasBoundaryValue F w) :
    HasBoundaryValue (kernel F) (fun f => conj (w (conjugateTest realSign f))) := by
  intro f η hη
  have ht := (Complex.continuous_conj.tendsto _).comp
    (hb (conjugateTest realSign f) _ (forward_signed hη))
  refine ht.congr fun ε => ?_
  simp only [Function.comp_apply,kernel,signed_approach]
  exact (reflected_integral realSign f
    (fun x => F (approach x (joint imagSign n η) ε))).symm

end UniqueCFT.GNS.Spectrum.Edge
end
