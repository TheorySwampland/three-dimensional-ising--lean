module

public import StressTensor.IsingIII.TTT.BasisKernel.Basic
import UniqueCFT.Analysis.Newton

/-! Smoothness of the explicit tensor profile and of the separated
three-stress amplitudes, computed entry by entry. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open scoped Topology ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X}

private def Regular (A : X → Tensor) (z : X) : Prop :=
  ∀ i j, ContDiffAt ℝ ∞ (fun x => A x i j) z

variable {R A B C : X → Tensor}

private theorem regular_const (M : Tensor) : Regular (fun _ => M) z :=
  fun _ _ => contDiffAt_const

private theorem Regular.mul (ha : Regular A z) (hb : Regular B z) :
    Regular (fun x => A x * B x) z := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (ha i k).mul (hb k j)

private theorem Regular.pair (ha : Regular A z) (hb : Regular B z) :
    ContDiffAt ℝ ∞ (fun x => contract (A x) (B x)) z :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (ha i j).mul (hb i j)

private theorem Regular.rotate (hr : Regular R z) (M : Tensor) :
    Regular (fun x => transform (R x) M) z := by
  have ht : Regular (fun x => (R x).transpose) z := fun i j => hr j i
  exact (hr.mul (regular_const M)).mul ht

private theorem Regular.sympart (ha : Regular A z) : Regular (fun x => st (A x)) z := by
  have ht : ContDiffAt ℝ ∞ (fun x => (A x).trace) z :=
    ContDiffAt.sum fun i _ => ha i i
  intro i j
  simp only [st, tensor_polar, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  exact (contDiffAt_const.mul ((ha i j).add (ha j i))).sub
    ((ht.div_const _).mul contDiffAt_const)

private theorem Regular.projector (hr : Regular R z) : Regular (fun x => proj (R x)) z := by
  intro i j
  simp only [proj, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  exact contDiffAt_const.mul (contDiffAt_const.sub (hr i j))

private theorem Regular.transverse (hr : Regular R z) : Regular (fun x => plane (R x)) z :=
  fun i j => contDiffAt_const.sub (hr.projector i j)

private theorem Regular.scalarPart (hr : Regular R z) (ha : Regular A z) :
    ContDiffAt ℝ ∞ (fun x => scalar (R x) (A x)) z :=
  hr.projector.pair ha.sympart

private theorem Regular.vectorPart (hr : Regular R z) (ha : Regular A z) :
    Regular (fun x => vector (R x) (A x)) z :=
  (hr.transverse.mul ha.sympart).mul hr.projector

private theorem Regular.blockPart (hr : Regular R z) (ha : Regular A z) :
    Regular (fun x => block (R x) (A x)) z := by
  have hm := (hr.transverse.mul ha.sympart).mul hr.transverse
  intro i j
  simp only [block, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (hm i j).add (((hr.scalarPart ha).div_const 2).mul (hr.transverse i j))

private theorem Regular.mixedPart (hr : Regular R z)
    (ha : Regular A z) (hb : Regular B z) (hc : Regular C z) :
    ContDiffAt ℝ ∞ (fun x => mixed (R x) (A x) (B x) (C x)) z :=
  (((hr.vectorPart hb).pair ((hr.blockPart ha).mul (hr.vectorPart hc))).add
    ((hr.vectorPart hc).pair ((hr.blockPart ha).mul (hr.vectorPart hb)))).div_const 2

private theorem shape_smooth (p q : ℝ) (hr : Regular R z)
    (ha : Regular A z) (hb : Regular B z) (hc : Regular C z) :
    ContDiffAt ℝ ∞ (fun x => shape p q (R x) (A x) (B x) (C x)) z := by
  have sa := hr.scalarPart ha
  have sb := hr.scalarPart hb
  have sc := hr.scalarPart hc
  have va := hr.vectorPart ha
  have vb := hr.vectorPart hb
  have vc := hr.vectorPart hc
  have ba := hr.blockPart ha
  have bb := hr.blockPart hb
  have bc := hr.blockPart hc
  exact ((((contDiffAt_const.mul sa).mul sb).mul sc).add
    (contDiffAt_const.mul (((sa.mul (vb.pair vc)).add (sb.mul (vc.pair va))).add
      (sc.mul (va.pair vb))))).add
    (contDiffAt_const.mul (((sa.mul (bb.pair bc)).add (sb.mul (bc.pair ba))).add
      (sc.mul (ba.pair bb)))) |>.add
    (contDiffAt_const.mul (((hr.mixedPart ha hb hc).add (hr.mixedPart hb hc ha)).add
      (hr.mixedPart hc ha hb)))

private theorem radial_smooth {v : X → Point 2} (hv : ContDiffAt ℝ ∞ v z) (hn : v z ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => radius (v x)) z := by
  have hr : ContDiffAt ℝ ∞ radius (v z) := by
    simpa only [sub_zero] using contDiffAt_radius_sub hn
  exact hr.comp z hv

private theorem reflection_smooth {v : X → Point 2} (hv : ContDiffAt ℝ ∞ v z) (hn : v z ≠ 0) :
    Regular (fun x => inversionMatrix (v x)) z := by
  have hr := (contDiffAt_const (c := (2 : ℝ))).fun_div ((radial_smooth hv hn).pow 2)
    (pow_ne_zero _ (radius_pos_of_ne _ hn).ne')
  intro i j
  simp only [inversionMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  exact contDiffAt_const.sub (hr.mul ((contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv j)))

private theorem value_at (p q : ℝ) (U V W : Tensor) {u x y : X → Point 2}
    (hu : ContDiffAt ℝ ∞ u z) (hx : ContDiffAt ℝ ∞ x z) (hy : ContDiffAt ℝ ∞ y z)
    (hux : u z ≠ x z) (huy : u z ≠ y z) (hxy : x z ≠ y z) :
    ContDiffAt ℝ ∞ (fun t => value p q (u t) (x t) (y t) U V W) z := by
  have h₁ := reflection_smooth (hx.sub hy) (sub_ne_zero.mpr hxy)
  have h₂ := reflection_smooth (hx.sub hu) (sub_ne_zero.mpr hux.symm)
  have h₃ := reflection_smooth (hu.sub hy) (sub_ne_zero.mpr huy)
  have hl : Regular (fun t => loop (u t) (x t) (y t)) z := (h₁.mul h₂).mul h₃
  have hw : ContDiffAt ℝ ∞ (fun t => weight (u t) (x t) (y t)) z :=
    contDiffAt_const.mul ((((radial_smooth (hu.sub hx) (sub_ne_zero.mpr hux)).mul
      (radial_smooth (hu.sub hy) (sub_ne_zero.mpr huy))).mul
      (radial_smooth (hx.sub hy) (sub_ne_zero.mpr hxy))).pow 3)
  exact (shape_smooth p q hl (h₃.rotate U) (h₁.rotate V) (hl.rotate W)).fun_div hw
    (weight_pos hux huy hxy).ne'

/-- The ordered three-point expression is jointly smooth off all diagonals. -/
theorem value_smooth (p q : ℝ) (A B C : Tensor) :
    ContDiffOn ℝ ∞ (fun x : Config 2 3 => value p q (x 0) (x 1) (x 2) A B C)
      {x | Function.Injective x} := by
  intro x hx
  change Function.Injective x at hx
  have he (i : Fin 3) : ContDiffAt ℝ ∞ (fun y : Config 2 3 => y i) x :=
    (contDiff_apply ℝ _ i).contDiffAt
  exact (value_at p q A B C (he 0) (he 1) (he 2) (hx.ne (by decide))
    (hx.ne (by decide)) (hx.ne (by decide))).contDiffWithinAt

/-- The homogeneous profile is smooth away from its only singularity. -/
theorem profile_smooth (p q : ℝ) (A C B : Tensor) {z : Point 2} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun u => profile p q A C u B) z := by
  have hr := reflection_smooth (z := z) contDiffAt_id hz
  exact (shape_smooth p q hr (regular_const A) (regular_const B) (hr.rotate C)).fun_div
    ((radial_smooth (z := z) contDiffAt_id hz).pow 3) (pow_ne_zero _ (radius_pos_of_ne _ hz).ne')

/-- The middle-slot derivative exists for arbitrary fixed endpoint tests. -/
theorem value_diff_middle (p q : ℝ) (A B C : Tensor) {u x y : Point 2}
    (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    DifferentiableAt ℝ (fun z => value p q u z y A B C) x :=
  (value_at p q A B C (z := x) (contDiffAt_const (c := u)) contDiffAt_id
    (contDiffAt_const (c := y)) hux huy hxy).differentiableAt (by simp)

end StressTensor.IsingIII.TTT.BasisKernel
end
