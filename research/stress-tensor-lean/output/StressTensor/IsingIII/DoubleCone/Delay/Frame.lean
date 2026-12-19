module

public import StressTensor.IsingIII.DoubleCone.Delay.Smooth
public import StressTensor.IsingIII.DoubleCone.Differential.Main
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! At height zero the spatial Jacobian is block diagonal. Its determinant
is a product of positive cubes even for the empty configuration. -/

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

theorem sweep_direction (c : Fin n → ℝ) {X : Config 2 n} (hx : ∀ i, X i ∈ cone)
    (s : ℝ) (v : Config 2 n) :
    fderiv ℝ (sweep c) (0,s,X) (0,0,v) =
      fun i => realPoint (scale (X i) • (L (X i)).mulVec (v i)) := by
  let line := fun t : ℝ => X + t • v
  have hd : HasDerivAt line v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add X)
  have h₀ : line 0 = X := by simp [line]
  let p := fun t => ((0 : ℝ),s,line t)
  have hp : HasDerivAt p (0,0,v) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk hd)
  have hg : HasDerivAt (sweep c ∘ p) (fun i => realPoint (scale (X i) • (L (X i)).mulVec (v i))) 0 := by
    simp only [p, Function.comp_def, sweep_base]
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    have hi := hasDerivAt_pi.mp hd i
    have hg' : HasFDerivAt g (scale (X i) • (L (X i)).toLin'.toContinuousLinearMap) (line 0 i) := by
      rw [h₀]
      exact deriv_g (d_pos (hx i))
    have hu := HasFDerivAt.comp_hasDerivAt (f := fun t => line t i) (l := g) 0 hg' hi
    exact HasFDerivAt.comp_hasDerivAt (f := fun t => g (line t i) j)
      (l := Complex.ofRealCLM) 0 Complex.ofRealCLM.hasFDerivAt (hasDerivAt_pi.mp hu j)
  have hr : HasFDerivAt (sweep c) (fderiv ℝ (sweep c) (0,s,X)) (p 0) := by
    rw [show p 0 = (0,s,X) by simp [p, h₀]]
    exact ((smooth_sweep c (p := (0,s,X)) hx).differentiableAt (by simp)).hasFDerivAt
  exact (hr.comp_hasDerivAt 0 hp).unique hg

theorem frame_base (c : Fin n → ℝ) {X : Config 2 n} (hx : ∀ i, X i ∈ cone) (s : ℝ) :
    Boundary.frame (sweep c) (0,s,X) =
      (blockDiagonal (fun i => realMatrix (scale (X i) • L (X i)))).submatrix
        (Equiv.prodComm (Fin n) (Fin 3)) (Equiv.prodComm (Fin n) (Fin 3)) := by
  ext i j : 1
  rw [Boundary.frame_apply, Boundary.along, sweep_direction c hx, submatrix_apply]
  simp only [Equiv.prodComm_apply, blockDiagonal_apply, Prod.fst_swap, Prod.snd_swap,
    realMatrix, of_apply, Matrix.smul_apply, realPoint, Pi.smul_apply, smul_eq_mul]
  by_cases he : i.1 = j.1
  · rw [ite_eq_left he, Boundary.axis, show (Pi.single j.1 (Pi.single j.2 (1 : ℝ)) : Config 2 n) i.1 = Pi.single j.2 1 by rw [he, Pi.single_eq_same], mulVec_single_one]
    rfl
  · simp [Boundary.axis, he]

theorem frame_det (c : Fin n → ℝ) {X : Config 2 n} (hx : ∀ i, X i ∈ cone) (s : ℝ) :
    (Boundary.frame (sweep c) (0,s,X)).det = ∏ i, ((scale (X i) : ℂ) ^ 3) := by
  rw [frame_base c hx, det_submatrix_equiv_self, det_blockDiagonal]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (Complex.ofRealHom.mapMatrix (scale (X i) • L (X i))).det = _
  rw [← RingHom.map_det, det_smul, det_L (d_pos (hx i)), mul_one, Fintype.card_fin, map_pow]
  rfl

theorem frame_base_ne (c : Fin n → ℝ) (hx : ∀ X ∈ S, ∀ i, X i ∈ cone) :
    ∀ p ∈ box S 0, (Boundary.frame (sweep c) p).det ≠ 0 := by
  rintro ⟨e,s,X⟩ ⟨hm,_,hX⟩
  change e ∈ Icc (0 : ℝ) 0 at hm
  obtain rfl := le_antisymm hm.2 hm.1
  rw [frame_det c (hx _ hX)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (scale_pos (hx X hX i)).ne')

#check @sweep_direction
#print axioms sweep_direction
#check @frame_base
#print axioms frame_base
#check @frame_det
#print axioms frame_det
#check @frame_base_ne
#print axioms frame_base_ne

end StressTensor.IsingIII.DoubleCone.Delay
end
