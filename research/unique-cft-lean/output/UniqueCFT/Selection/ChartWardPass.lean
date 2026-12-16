module

public import UniqueCFT.Selection.ChartWardJet
import Mathlib.Tactic.Abel

/-! Passing a pairing from redundant labels to the center readout.
The label space can have larger dimension and the output can carry an
extra kernel term. All identities here work over a commutative ring. -/

@[expose] public section
namespace UniqueCFT.Selection.ChartWard

open scoped Matrix

variable {ι κ γ R : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Fintype γ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]

/-- In a finite jet ring, the kernel intertwiner vanishes by nilpotence.
It suffices to have a right inverse of the kernel gap. -/
theorem kill_kernel {B : Matrix ι ι R} {Y : Matrix ι γ R} {C V : Matrix γ γ R}
    {n : ℕ} (hn : (1 - B) ^ n = 0) (hC : (1 - C) * V = 1)
    (hY : B * Y = Y * C) : Y = 0 := by
  have hstep : (1 - B) * Y * V = Y := by
    rw [show (1 - B) * Y = Y * (1 - C) by
      rw [Matrix.sub_mul, Matrix.one_mul, hY, Matrix.mul_sub, Matrix.mul_one]]
    rw [Matrix.mul_assoc, hC, Matrix.mul_one]
  have hpow (j : ℕ) : (1 - B) ^ j * Y * V ^ j = Y := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ' V, Matrix.mul_assoc _ (1 - B), ← Matrix.mul_assoc _ V,
        Matrix.mul_assoc _ ((1 - B) * Y), hstep, ih]
  have h := hpow n
  rw [hn, Matrix.zero_mul, Matrix.zero_mul] at h
  exact h.symm

/-- Symmetry passes to an inverse described by its product equations. -/
theorem inverse_symmetric {H U : Matrix ι ι R} (hH : H.IsSymm) (hu : H * U = 1) :
    U.IsSymm := by
  have h := congrArg Matrix.transpose hu
  rw [Matrix.transpose_mul, hH.eq, Matrix.transpose_one] at h
  unfold Matrix.IsSymm
  calc
    Uᵀ = Uᵀ * (H * U) := by rw [hu, mul_one]
    _ = U := by rw [← mul_assoc, h, one_mul]

/-- Defect for the inverse pairing. -/
theorem inverse_defect {H U : Matrix ι ι R} (hu : H * U = 1) (hu' : U * H = 1)
    (F : Matrix ι ι R) : F * U - U * Fᵀ = U * (H * F - Fᵀ * H) * U := by
  rw [mul_sub, ← mul_assoc U H, hu', one_mul, sub_mul, mul_assoc _ _ U,
    mul_assoc _ H, hu, mul_one]

/-- Imposing the pairing on the dual space reverses its defect. -/
theorem dual_defect {R₀ K : Matrix ι ι R} (hk : K * R₀ = 1) (hk' : R₀ * K = 1)
    (B : Matrix ι ι R) : K * B - Bᵀ * K = K * (B * R₀ - R₀ * Bᵀ) * K := by
  rw [mul_sub, ← mul_assoc K R₀, hk, one_mul, sub_mul, mul_assoc _ _ K,
    mul_assoc _ R₀, hk', mul_one]

/-- Push the inverse pairing through a possibly rectangular readout. -/
def push (W : Matrix ι κ R) (U : Matrix κ κ R) : Matrix ι ι R := W * U * Wᵀ

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem push_symmetric (W : Matrix ι κ R) {U : Matrix κ κ R} (hu : U.IsSymm) :
    (push W U).IsSymm := by
  simp only [push, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
    hu.eq, Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Exact decomposition into one term for label reciprocity and two
terms for the error in the intertwining of the step. -/
theorem push_defect (B : Matrix ι ι R) (W : Matrix ι κ R) (F U : Matrix κ κ R) :
    let Z := B * W - W * F
    B * push W U - push W U * Bᵀ =
      W * (F * U - U * Fᵀ) * Wᵀ + (Z * U * Wᵀ - W * U * Zᵀ) := by
  dsimp only [push]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc]
  abel

/-- An exact reciprocal label step induces a reciprocal center step,
even when the original intertwining relation contains a kernel error.
The inverse pairings are supplied only through their defining identities. -/
theorem pass_symmetry {B K : Matrix ι ι R} {H U F : Matrix κ κ R}
    {W : Matrix ι κ R} {Y : Matrix ι γ R} {E : Matrix γ κ R} {C V : Matrix γ γ R}
    {n : ℕ} (hn : (1 - B) ^ n = 0) (hC : (1 - C) * V = 1) (hY : B * Y = Y * C)
    (hW : B * W = W * F + Y * E) (hH : H.IsSymm) (hF : H * F = Fᵀ * H)
    (hu : H * U = 1) (hu' : U * H = 1)
    (hk : K * push W U = 1) (hk' : push W U * K = 1) :
    K.IsSymm ∧ K * B = Bᵀ * K := by
  have hz := kill_kernel hn hC hY
  rw [hz, Matrix.zero_mul, add_zero] at hW
  refine ⟨inverse_symmetric (push_symmetric W (inverse_symmetric hH hu)) hk', ?_⟩
  apply sub_eq_zero.mp
  rw [dual_defect hk hk' B, push_defect B W F U, inverse_defect hu hu' F, hF, hW]
  simp

end UniqueCFT.Selection.ChartWard
