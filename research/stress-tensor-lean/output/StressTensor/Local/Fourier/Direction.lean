module

public import StressTensor.Local.Fourier.Basic
import UniqueCFT.Lattice.Fusion.Leg.Regular

/-! The affine velocity may be smoothly cut off outside the observation
domain. On every observed site its Ward displacement is exactly the
specified lattice displacement, including the sites along the boundary. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Fourier

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped ContDiff

def cutoff (M : ℕ) : ContDiffBump (0 : Point 2) :=
  ⟨M+1, M+2, by positivity, by linarith⟩

def field (M : ℕ) (A : Tensor) (d : Fin 3) : RealTest :=
  let f : Point 2 → ℝ := fun x => A.mulVec x d * cutoff M x
  have hc : HasCompactSupport f := (cutoff M).hasCompactSupport.mul_left
  have hd : ContDiff ℝ ∞ f := by
    refine ContDiff.mul ?_ (cutoff M).contDiff
    unfold Matrix.mulVec dotProduct
    exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ _ i)
  hc.toSchwartzMap hd

theorem field_apply (M : ℕ) (A : Tensor) {x : Point 2} (hx : ‖x‖ ≤ (M:ℝ)) (d : Fin 3) :
    field M A d x = A.mulVec x d := by
  change A.mulVec x d * cutoff M x = _
  rw [(cutoff M).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx.trans (le_add_of_nonneg_right zero_le_one)), mul_one]

variable {s M : ℕ}

theorem velocity_eq (hs : 0 < s) (A : Tensor) (i : Site) (hi : i ∈ Affine.domain s M) :
    Ward.latticeVelocity (s:ℝ)⁻¹ (field M A) i = Affine.velocity A 0 i := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hnorm : ‖latticePoint (s:ℝ)⁻¹ i‖ ≤ (M:ℝ) := by
    rw [UniqueCFT.Fusion.scaled_norm (inv_pos.mpr hs'), inv_mul_le_iff₀ hs']
    exact (Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp hi)).trans
      (Nat.floor_le (by positivity))
  have he : latticePoint (s:ℝ)⁻¹ i = (s:ℝ)⁻¹ • latticePoint 1 i := by
    ext d
    simp [latticePoint]
  ext d
  rw [Ward.latticeVelocity, field_apply M A hnorm, Affine.velocity, sub_zero, he,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem direction_eq (hs : 0 < s) (A : Tensor) (b : Site → ℝ) (σ : SpinConfiguration) :
    Affine.rawDirection (Affine.domain s M) b (Affine.velocity A 0) 0 σ =
      Affine.rawDirection (Affine.domain s M) b (Ward.latticeVelocity (s:ℝ)⁻¹ (field M A))
        (Ward.latticeGain (s:ℝ)⁻¹ 0 (field M A)) σ := by
  ext i
  simp only [Affine.rawDirection, Affine.change, velocity_eq hs A i.val i.property,
    Ward.latticeGain, zero_div, zero_mul, Pi.zero_apply, WithLp.ofLp_toLp]

end StressTensor.Local.Fourier
end
