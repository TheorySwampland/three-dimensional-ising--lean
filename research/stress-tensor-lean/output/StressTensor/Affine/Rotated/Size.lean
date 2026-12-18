module

public import StressTensor.Affine.Rotated.Basic
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The ambient norm on Point 2 is the maximum norm. An orthogonal
map has operator norm at most two for this norm in three dimensions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Matrix StressTensor.Local
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box_card_cast)

variable {U : Tensor} {o x : Point 2} {s L M : ℕ} {i j : Site}

theorem transpose_orthogonal (hU : U.transpose * U = 1) :
    U.transpose.transpose * U.transpose = 1 := by
  rw [transpose_transpose, mul_eq_one_comm.mp hU]

theorem norm_mulVec (hU : U.transpose * U = 1) (x : Point 2) : ‖U *ᵥ x‖ ≤ 2*‖x‖ := by
  have hl (y : Point 2) : ‖y‖ ≤ radius y := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro d
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ d)
  refine (hl _).trans ?_
  rw [TwoPoint.radius_mulVec hU]
  refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Fin 3, ‖x‖^2 := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x d) _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      nlinarith [sq_nonneg ‖x‖]

theorem coord_inverse (hU : U.transpose * U = 1) (o x : Point 2) :
    U *ᵥ coord U o x = x-o := by
  rw [coord, mulVec_mulVec, mul_eq_one_comm.mp hU, one_mulVec]

theorem owner_near (U : Tensor) (o x : Point 2) :
    ‖coord U o x - latticePoint 1 (owner U o x)‖ ≤ 1/2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
  intro d
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le, latticePoint, one_mul]
  have he := Int.floor_eq_iff.mp (show ⌊coord U o x d + 1/2⌋ = owner U o x d from rfl)
  constructor <;> linarith

theorem owner_of_near (h : ‖coord U o x - latticePoint 1 j‖ < 1/2) :
    owner U o x = j := by
  funext d
  have hh := (norm_le_pi_norm (coord U o x - latticePoint 1 j) d).trans_lt h
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt, latticePoint, one_mul] at hh
  rw [owner, Int.floor_eq_iff]
  constructor <;> linarith

theorem center_near (hU : U.transpose * U = 1) (o x : Point 2) :
    ‖x - center U o (owner U o x)‖ ≤ 1 := by
  have h := norm_mulVec hU (coord U o x - latticePoint 1 (owner U o x))
  rw [mulVec_sub, coord_inverse hU, sub_sub] at h
  exact h.trans (by linarith [owner_near U o x])

theorem norm_point (hU : U.transpose * U = 1) (o x : Point 2) :
    ‖x‖ ≤ ‖o‖ + 2*‖coord U o x‖ := by
  have h := norm_mulVec hU (coord U o x)
  rw [coord_inverse hU] at h
  exact (norm_le_norm_sub_add x o).trans ((add_le_add h le_rfl).trans_eq (add_comm _ _))

theorem domain_iff (hU : U.transpose * U = 1) (hs : 0 < s)
    (hL : ‖o‖ + 2*(M:ℝ) ≤ L) (i : Site) :
    i ∈ domain U o s L M ↔ ‖coord U o (latticePoint (Grid.mesh s) i)‖ ≤ M := by
  rw [mem_domain, Grid.mem_box hs]
  refine and_iff_right_of_imp fun h => (norm_point hU o _).trans ?_
  linarith

theorem card_labels (M : ℕ) : (Fintype.card (Labels M):ℝ) = (2*(M:ℝ)+1)^3 := by
  rw [Fintype.card_coe]
  exact box_card_cast M

end StressTensor.Affine.Rotated
end
