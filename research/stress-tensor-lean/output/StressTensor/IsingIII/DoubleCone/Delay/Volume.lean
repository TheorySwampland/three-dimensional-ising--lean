module

public import StressTensor.IsingIII.DoubleCone.Delay.Limit
public import StressTensor.IsingIII.DoubleCone.Region.Inverse
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Restore the real volume change after the curved displacement has
been reduced to a vertical one. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Delay

open Matrix Filter Set QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open UniqueCFT.Diamond (time)
open UniqueCFT.Diamond.Domain (vertical vertical_im)
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Tube
open ComplexChart
open scoped Topology ContDiff

variable {n : ℕ} {K : Set (Point 2)} {c : Fin n → ℝ}

open Boundary (Param Regular box)
variable {X : Config 2 n} {S : Set (Config 2 n)} {b : ℝ}
open MeasureTheory
open Boundary (Amplitude Lift Varies interiorBox)
variable {F : ComplexConfig 2 n → ℂ} {A : Input n → ℂ}

def positions (X : Config 2 n) : Config 2 n := g ∘ X

def differential (X : Config 2 n) : Config 2 n →L[ℝ] Config 2 n :=
  ContinuousLinearMap.piMap (fun i => fderiv ℝ g (X i))

def jacobian (X : Config 2 n) : ℝ := ∏ i, scale (X i) ^ 3

theorem open_cube {O : Set (Point 2)} (ho : IsOpen O) (n : ℕ) : IsOpen (cube O n) := by
  rw [cube, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => ho.preimage (continuous_apply i)

theorem positions_bijOn (n : ℕ) :
    BijOn positions (cube cone n) (cube wedge n) := by
  refine ⟨fun _ hx i => g_mem (hx i), ?_, ?_⟩
  · intro X hX Y hY he
    exact funext fun i => g_bijOn.injOn (hX i) (hY i) (congrFun he i)
  · intro X hX
    exact ⟨gInv ∘ X, fun i => gInv_mem (hX i), funext fun i => g_gInv (hX i)⟩

theorem deriv_positions (hx : X ∈ cube cone n) :
    HasFDerivAt positions (differential X) X :=
  hasFDerivAt_pi.mpr fun i =>
    ((contDiffAt_g (d_pos (hx i))).differentiableAt (by simp)).hasFDerivAt.comp X
      (f := fun y : Config 2 n => y i) (hasFDerivAt_apply i X)

theorem det_positions (hx : X ∈ cube cone n) : |(differential X).det| = jacobian X := by
  have he : (differential X).det = ∏ i, (fderiv ℝ g (X i)).det :=
    LinearMap.det_pi (fun i => (fderiv ℝ g (X i)).toLinearMap)
  rw [he, Finset.abs_prod]
  exact Finset.prod_congr rfl fun i _ => abs_det_fderiv_g (d_pos (hx i))

/-- Change variables only on the open coordinate chart. Compact windows
ensure the two extended integrands vanish on its complement. -/
theorem change_integral {P Q : Config 2 n → ℂ}
    (hp : ∀ X ∉ cube cone n, P X = 0) (hq : ∀ Y ∉ cube wedge n, Q Y = 0)
    (he : ∀ X ∈ cube cone n, P X = (jacobian X : ℂ) * Q (g ∘ X)) :
    (∫ X, P X) = ∫ Y, Q Y := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hm := (open_cube isOpen_cone n).measurableSet
  have hv := integral_image_eq_integral_abs_det_fderiv_smul volume hm (f' := differential)
    (fun _ hx => (deriv_positions hx).hasFDerivWithinAt) (positions_bijOn n).injOn Q
  rw [(positions_bijOn n).image_eq] at hv
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hp,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hq, hv]
  refine setIntegral_congr_fun hm fun x hx => ?_
  rw [he x hx, det_positions hx, Complex.real_smul]
  rfl

/-- The branch for all complex conformal powers on this chart. -/
def positiveDenominator (n : ℕ) : Set (ComplexConfig 2 n) :=
  {z | ∀ i, 0 < (dC (z i)).re}

theorem vertical_branch {X : Config 2 n} (hx : X ∈ cube cone n) (c : Fin n → ℝ) (u : ℝ) :
    verticalPoints c u X ∈ positiveDenominator n :=
  fun i => shifted_pos (hx i) _

/-- With a compact real source test, all boundary weights are evaluated
at real points after the deformation. -/
theorem TubeBound.window_limit (hF : TubeBound F) (ho : Ordered K c)
    (hK : IsCompact K) (hk : K ⊆ cone)
    {P Q : Config 2 n → ℂ} {W : ComplexConfig 2 n → ℂ}
    (hP : ContDiff ℝ ∞ P) (hs : ∀ X ∉ cube K n, P X = 0)
    (hq : ∀ Y ∉ cube wedge n, Q Y = 0)
    (hw : ∀ z ∈ positiveDenominator n, ContDiffAt ℂ ∞ W z)
    (he : ∀ X ∈ cube cone n, P X * W (realPoint ∘ X) = (jacobian X : ℂ) * Q (g ∘ X))
    {l : ℂ} (hv : Tendsto (fun e => ∫ Y, Q Y * F (verticalPoints c e Y))
      (𝓝[>] (0 : ℝ)) (𝓝 l)) :
    Tendsto (fun e => ∫ X, P X * W (verticalPoints c e X) * F (gC ∘ verticalPoints c e X))
      (𝓝[>] (0 : ℝ)) (𝓝 l) := by
  let A : Input n → ℂ := fun p => P p.2 * W (verticalPoints c p.1 p.2)
  have hA (p : Input n) (hp : p.2 ∈ cube K n) : ContDiffAt ℝ ∞ A p := by
    have hZ := (smooth_vertical c).contDiffAt (x := p)
    have hD := vertical_branch (X := p.2) (fun i => hk (hp i)) c p.1
    exact (hP.contDiffAt.comp p (f := Prod.snd) contDiffAt_snd).mul
      (((hw _ hD).restrict_scalars ℝ).comp p (f := fun q => verticalPoints c q.1 q.2) hZ)
  have ha (p : Input n) (hp : p.2 ∉ cube K n) : A p = 0 := by
    dsimp only [A]
    rw [hs _ hp, zero_mul]
  have ht : Tendsto (fun e => ∫ X, F (verticalPoints c e (g ∘ X)) * A (0,X))
      (𝓝[>] (0 : ℝ)) (𝓝 l) := by
    refine hv.congr fun e => Eq.symm (change_integral ?_ ?_ ?_)
    · intro X hx
      rw [ha _ (fun h => hx fun i => hk (h i)), mul_zero]
    · intro Y hy
      rw [hq Y hy, zero_mul]
    · intro X hx
      have h₀ : verticalPoints c 0 X = realPoint ∘ X := by
        funext i
        simp only [verticalPoints, zero_mul, shifted_zero, Function.comp_apply]
      dsimp only [A]
      rw [h₀, he _ hx]
      ring
  refine (hF.change ho hK hk hA ha ht).congr fun e => ?_
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

#check @positions_bijOn
#print axioms positions_bijOn
#check @deriv_positions
#print axioms deriv_positions
#check @det_positions
#print axioms det_positions
#check @change_integral
#print axioms change_integral
#check @vertical_branch
#print axioms vertical_branch
#check @TubeBound.window_limit
#print axioms TubeBound.window_limit

end StressTensor.IsingIII.DoubleCone.Delay
end
