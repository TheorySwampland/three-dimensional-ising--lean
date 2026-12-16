module

public import UniqueCFT.Entropy.Purification.Graph
public import UniqueCFT.Entropy.Purification.Projection
import Mathlib.Basic.Real.Pointwise
import Mathlib.Tactic.Ring

/-! The signed graph coordinates absorb the variational weights.
In either graph the improvement in squared distance is the spectral
parameter times the original variational score. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Purification

open Amplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι]

def complexGain (x y : Pair ι H) : ℝ := 2 * (inner ℂ x y).re - ‖y‖ ^ 2

private theorem scaled_gain (δ y : H) (z : Space ι H) {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    complexGain (pair δ (0 : Space ι H)) (pair (t • y) (Real.sqrt (t*p) • z)) =
      t * (2 * (inner ℂ δ y).re - (t * ‖y‖^2 + p * ‖z‖^2)) := by
  have hn (u : H) (w : Space ι H) : ‖pair u w‖^2 = ‖u‖^2 + ‖w‖^2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  rw [complexGain, inner_pair, inner_zero_left, add_zero, hn, ← Complex.coe_smul,
    inner_smul_right, Complex.re_ofReal_mul, norm_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    Real.sq_sqrt (mul_pos ht hp).le]
  ring

variable [CompleteSpace H] (M : VonNeumannAlgebra H) (ξ : H) (η : Space ι H) (δ : H)
    {t p : ℝ}

theorem direct_gain (ht : 0 < t) (hp : 0 < p) :
    (⨆ X : ↥M, complexGain (pair δ (0 : Space ι H)) (direct ξ η t p X.val)) =
      t * directScore M ξ η δ t p := by
  rw [directScore, Real.mul_iSup_of_nonneg ht.le]
  exact iSup_congr fun X => scaled_gain δ (X.val ξ) (diag ι (star X.val) η) ht hp

theorem dual_gain (ht : 0 < t) (hp : 0 < p) :
    (⨆ B : ↥(intertwiners ι M), complexGain (pair δ (0 : Space ι H)) (dual ξ η t p B.val)) =
      t * dualScore M ξ η δ t p := by
  rw [dualScore, Real.mul_iSup_of_nonneg ht.le]
  apply iSup_congr
  intro B
  rw [dual, ← smul_neg, scaled_gain _ _ _ ht hp, norm_neg]

end UniqueCFT.Entropy.PulseWord.Algebra.Purification
end
