module

public import StressTensor.IsingIII.DoubleCone.Boundary.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.LeftRightNhds

/-! Use the complex span of the spatial derivatives to lift parameter
directions. The inverse frame remains smooth through height zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Boundary

open Filter Set Matrix QFTInfra.Foundation
open scoped Topology ContDiff

#check @Regular
#check @Lift
#check @radial
#check @along
#check @box
#check @ComplexConfig
#check @ContDiffAt.fderiv_right
#check @ContDiffAt.clm_apply
#check @contDiffAt_pi
#check @ContDiffAt.sum
#check @contDiffAt_prod
#check @ContDiffAt.mul
#check @ContDiffAt.inv
#check @ContDiffAt.continuousAt
#check @ContinuousAt.eventually_ne
#check @Matrix.det_apply'
#check @Matrix.adjugate_apply
#check @Matrix.updateRow_apply
#check @Matrix.inv_def
#check @Ring.inverse_eq_inv
#check @Matrix.smul_apply
#check @Matrix.mulVec_mulVec
#check @Matrix.mul_nonsing_inv
#check @Matrix.one_mulVec
#check @isUnit_iff_ne_zero
#check @Finset.sum_apply
#check @Pi.smul_apply
#check @IsCompact.eventually_forall_of_forall_eventually
#check @mem_nhdsWithin_of_mem_nhds
#check @mem_nhdsGE_iff_exists_Icc_subset
#check @Iio_mem_nhds

variable {n : ℕ} {K : Set (Config 2 n)} {b : ℝ}
    {Z V : Param n → ComplexConfig 2 n} {v : Param n} {r : Param n → ℝ}

/-- Rows are the complex output components and columns are the real
integration directions. No height or homotopy column is included. -/
def frame (Z : Param n → ComplexConfig 2 n) (p : Param n) :
    Matrix (Index n) (Index n) ℂ :=
  Matrix.of fun i j => fderiv ℝ Z p (along j) i.1 i.2

theorem frame_apply (Z : Param n → ComplexConfig 2 n) (p : Param n) (i j : Index n) :
    frame Z p i j = fderiv ℝ Z p (along j) i.1 i.2 := rfl

private theorem regular_component (hV : Regular K b V) (i : Index n) :
    Regular K b (fun p => V p i.1 i.2) :=
  fun p hp => contDiffAt_pi.mp (contDiffAt_pi.mp (hV p hp) i.1) i.2

theorem regular_frame_direction (hZ : Regular K b Z) (v : Param n) :
    Regular K b (fun p => fderiv ℝ Z p v) :=
  fun p hp => ((hZ p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem regular_frame (hZ : Regular K b Z) (i j : Index n) :
    Regular K b (fun p => frame Z p i j) :=
  regular_component (regular_frame_direction hZ (along j)) i

private theorem regular_det (M : Param n → Matrix (Index n) (Index n) ℂ)
    (hM : ∀ i j, Regular K b (fun p => M p i j)) :
    Regular K b (fun p => (M p).det) := by
  intro p hp
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  exact contDiffAt_prod fun i _ => hM (σ i) i p hp

theorem regular_frame_det (hZ : Regular K b Z) :
    Regular K b (fun p => (frame Z p).det) :=
  regular_det (frame Z) (regular_frame hZ)

/-- Each cofactor is the determinant of a matrix with one constant row.
Only the scalar reciprocal needs a nonvanishing hypothesis. -/
theorem regular_frame_inv (hZ : Regular K b Z) (hi : ∀ p ∈ box K b, (frame Z p).det ≠ 0)
    (i j : Index n) : Regular K b (fun p => (frame Z p)⁻¹ i j) := by
  have ha : Regular K b (fun p => ((frame Z p).updateRow j (Pi.single i 1)).det) := by
    apply regular_det (fun p => (frame Z p).updateRow j (Pi.single i 1))
    intro a c q hq
    by_cases he : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simp only [Matrix.updateRow_ne he]
      exact regular_frame hZ a c q hq
  intro p hp
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  exact ((regular_frame_det hZ p hp).inv (hi p hp)).mul (ha p hp)

/-- Invert the spatial frame on V before reinserting the scalar factor.
No division by r is needed, even at zero height. -/
theorem lift_of_frame (hZ : Regular K b Z) (hi : ∀ p ∈ box K b, (frame Z p).det ≠ 0)
    (hV : Regular K b V) (hv : ∀ p ∈ box K b, fderiv ℝ Z p v = r p • V p) :
    Lift Z K b v r := by
  let w (p : Param n) (i : Index n) : ℂ := V p i.1 i.2
  let c (i : Index n) (p : Param n) : ℂ := ((frame Z p)⁻¹).mulVec (w p) i
  refine ⟨c, ?_, ?_⟩
  · intro i p hp
    change ContDiffAt ℝ ∞ (fun q => ∑ j, (frame Z q)⁻¹ i j * w q j) p
    exact ContDiffAt.sum fun j _ =>
      (regular_frame_inv hZ hi i j p hp).mul (regular_component hV j p hp)
  · intro p hp
    have he : (frame Z p).mulVec (fun i => c i p) = w p := by
      change (frame Z p).mulVec (((frame Z p)⁻¹).mulVec (w p)) = w p
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hi p hp)),
        Matrix.one_mulVec]
    rw [hv p hp]
    apply congrArg (fun u : ComplexConfig 2 n => r p • u)
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have he' := (congrFun he (i, j)).symm
    change V p i j = ∑ k, frame Z p (i, j) k * c k p at he'
    rw [he']
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem lift_radial_of_frame (hZ : Regular K b Z) (hi : ∀ p ∈ box K b, (frame Z p).det ≠ 0) :
    Lift Z K b radial (fun _ => 1) :=
  lift_of_frame hZ hi (regular_frame_direction hZ radial)
    (fun p _ => (one_smul ℝ (fderiv ℝ Z p radial)).symm)

/-- Nondegeneracy on the compact base gives one positive height that
works for all homotopy parameters and all points of K. -/
theorem exists_frame_box (hK : IsCompact K) (hZ : Regular K 0 Z)
    (hi : ∀ p ∈ box K 0, (frame Z p).det ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ p ∈ box K b, (frame Z p).det ≠ 0 := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ K, (frame Z (t, q)).det ≠ 0 := by
    refine (isCompact_Icc.prod hK).eventually_forall_of_forall_eventually ?_
    intro q hq
    have hm : ((0 : ℝ), q) ∈ box K 0 := ⟨⟨le_rfl, le_rfl⟩, hq⟩
    exact (regular_frame_det hZ _ hm).continuousAt.eventually_ne (hi _ hm)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds he)
  exact ⟨u, hu, fun p hp => hsub hp.1 p.2 hp.2⟩

theorem eventually_frame_box (hK : IsCompact K) (hZ : Regular K 0 Z)
    (hi : ∀ p ∈ box K 0, (frame Z p).det ≠ 0) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ p ∈ box K b, (frame Z p).det ≠ 0 := by
  obtain ⟨u, hu, hne⟩ := exists_frame_box hK hZ hi
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with b hb
  intro p hp
  exact hne p ⟨⟨hp.1.1, hp.1.2.trans (le_of_lt hb)⟩, hp.2⟩

#check @frame_apply
#print axioms frame_apply
#check @regular_frame_direction
#print axioms regular_frame_direction
#check @regular_frame
#print axioms regular_frame
#check @regular_frame_det
#print axioms regular_frame_det
#check @regular_frame_inv
#print axioms regular_frame_inv
#check @lift_of_frame
#print axioms lift_of_frame
#check @lift_radial_of_frame
#print axioms lift_radial_of_frame
#check @exists_frame_box
#print axioms exists_frame_box
#check @eventually_frame_box
#print axioms eventually_frame_box

end StressTensor.IsingIII.DoubleCone.Boundary
end
