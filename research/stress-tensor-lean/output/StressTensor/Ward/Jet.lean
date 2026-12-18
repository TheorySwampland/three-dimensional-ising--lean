module

public import StressTensor.Ward.Cell
public import StressTensor.Ward.Projection
public import StressTensor.Ward.Taylor

/-! Taylor decomposition of the actual observed displacement, in lattice
coordinates at a chosen center. The Jacobian splits into shear, infinitesimal
rotation and a scalar dilation with its matching amplitude gain. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

def gradient (v : Fin 3 → RealTest) (x : Point 2) : Tensor :=
  Matrix.of fun i j => partialTest j (v i) x

def rotation (v : Fin 3 → RealTest) (x : Point 2) : Tensor :=
  gradient v x - strain v x

theorem rotation_skew (v : Fin 3 → RealTest) (x : Point 2) :
    (rotation v x).transpose = -rotation v x := by
  ext i j
  simp only [rotation, gradient, strain, Matrix.of_apply, Matrix.sub_apply,
    Matrix.transpose_apply, Matrix.neg_apply]
  ring

theorem gradient_split (v : Fin 3 → RealTest) (x : Point 2) :
    gradient v x = project (strain v) x + rotation v x +
      (divergence v x / 3) • (1 : Tensor) := by
  rw [project, rotation, trace_strain]
  abel

theorem gradient_apply (v : Fin 3 → RealTest) (x d : Point 2) (i : Fin 3) :
    (gradient v x).mulVec d i = fderiv ℝ (v i) x d := by
  have he : d = ∑ j, d j • (Pi.single j 1 : Point 2) := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = ∑ j, fderiv ℝ (v i) x (d j • (Pi.single j 1 : Point 2)) := by
      simp only [gradient, Matrix.mulVec, Matrix.of_apply, dotProduct, partial_apply,
        map_smul, smul_eq_mul, mul_comm]
    _ = _ := by rw [← map_sum, ← he]

/-- Physical separation of the spin site from its cell center. -/
def offset (a : ℝ) (o x : Site) : Point 2 := latticePoint a x - latticePoint a o

theorem offset_eq (a : ℝ) (o x : Site) :
    offset a o x = a • latticePoint 1 (x - o) := by
  ext i
  simp [offset, latticePoint, mul_sub]

theorem gradient_velocity (v : Fin 3 → RealTest) {a : ℝ} (ha : 0 < a) (o x : Site) (i : Fin 3) :
    Affine.velocity (gradient v (latticePoint a o)) o x i =
      fderiv ℝ (v i) (latticePoint a o) (offset a o x) / a := by
  rw [Affine.velocity, gradient_apply, offset_eq, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ ha.ne']

/-- A pure tensor velocity without an amplitude variation. -/
def affine (o : Site) (A : Tensor) : Variation := (Affine.velocity A o, 0)

def rigid (a : ℝ) (v : Fin 3 → RealTest) (o : Site) : Variation :=
  (fun _ => latticeVelocity a v o, 0)

/-- The scalar matrix with its gain. Its continuum counterpart is the
infinitesimal centered dilation. -/
def scalar (w : ℝ) (o : Site) : Variation :=
  (Affine.velocity 1 o, fun _ => w)

def dilation (a w : ℝ) (v : Fin 3 → RealTest) (o : Site) : Variation :=
  (divergence v (latticePoint a o) / 3) • scalar w o

def quadratic (a w : ℝ) (v : Fin 3 → RealTest) (o : Site) : Variation :=
  (fun x i => coefficient (v i) (latticePoint a o) (offset a o x) 2 / 2 / a,
    fun x => w / 3 * fderiv ℝ (divergence v) (latticePoint a o) (offset a o x))

def remainder (a w : ℝ) (v : Fin 3 → RealTest) (o : Site) : Variation :=
  (fun x i =>
    (v i (latticePoint a x) - (v i (latticePoint a o) +
      fderiv ℝ (v i) (latticePoint a o) (offset a o x) +
      coefficient (v i) (latticePoint a o) (offset a o x) 2 / 2)) / a,
    fun x => w / 3 * (divergence v (latticePoint a x) -
      (divergence v (latticePoint a o) +
        fderiv ℝ (divergence v) (latticePoint a o) (offset a o x))))

theorem affine_add (o : Site) (A B : Tensor) :
    affine o (A+B) = affine o A + affine o B := by
  ext x
  · exact congrFun (Matrix.add_mulVec A B _) _
  · simp [affine]

theorem gradient_affine (a w : ℝ) (v : Fin 3 → RealTest) (o : Site) :
    (Affine.velocity (gradient v (latticePoint a o)) o,
      fun _ : Site => latticeGain a w v o) =
    affine o (project (strain v) (latticePoint a o)) +
      affine o (rotation v (latticePoint a o)) + dilation a w v o := by
  rw [gradient_split, ← affine_add]
  apply Prod.ext
  · funext x
    simp only [affine, dilation, scalar, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, Affine.velocity, Matrix.add_mulVec, Matrix.smul_mulVec]
  · funext x
    simp only [latticeGain, affine, dilation, scalar, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, zero_add, smul_eq_mul]
    ring

theorem deformation_split {a : ℝ} (ha : 0 < a) (w : ℝ) (v : Fin 3 → RealTest) (o : Site) :
    deformation a w v =
      affine o (project (strain v) (latticePoint a o)) +
      affine o (rotation v (latticePoint a o)) + dilation a w v o +
      rigid a v o + quadratic a w v o + remainder a w v o := by
  rw [← gradient_affine]
  apply Prod.ext
  · funext x i
    simp only [deformation, rigid, quadratic, remainder, Prod.fst_add, Pi.add_apply,
      latticeVelocity, gradient_velocity v ha]
    ring
  · funext x
    simp only [deformation, rigid, quadratic, remainder, Prod.snd_add, Pi.add_apply,
      Pi.zero_apply, latticeGain]
    ring

end StressTensor.Ward
end
