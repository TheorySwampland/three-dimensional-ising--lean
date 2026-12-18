module

public import StressTensor.Affine.Replica.Layer
public import StressTensor.Affine.Replica.Terminal

/-! Predictor bounds with the last spatial modulus charged only at the
single terminal layer. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open QFTModel.Ising3D UniqueCFT.Mixing UniqueCFT.Observation
open UniqueCFT.Report.Response (arm arm_pos arm_anti spin_abs)
open UniqueCFT.Transfer (atom)
open UniqueCFT.Entropy (Pattern)
open Signal

variable {ν : CriticalState} {D : Finset Site} {κ : Type} {π : ↥D → κ}
    {r n m k : ℕ} (c : Control ν)

namespace Control

theorem strict (hr : 0 < r) (hL : c.B * r ≤ 2^n) : r < 2^n := by
  have h := (Nat.mul_le_mul_right r c.two).trans hL
  omega

theorem terminal_move (hπ : Fits π r) (hr : 0 < r) (hL : c.B * r ≤ 2^n)
    (i : ↥D) (σ : SpinConfiguration) :
    |layer π ν n (n+1) i σ - Shell.pred ν (anchor π i).val (2^n) (anchor π i).val σ| ≤
      c.C / 2 * ((r : ℝ) / (2 : ℝ)^n)^c.ζ * arm ν (2^n) := by
  simpa only [layer, Replica.center, ite_true, Nat.cast_pow, Nat.cast_ofNat] using
    c.move _ _ _ _ hr hL (anchor_close hπ i) σ

theorem terminal_bound (hπ : Fits π r) (hr : 0 < r) (hL : c.B * r ≤ 2^n)
    (i : ↥D) (σ : SpinConfiguration) :
    |layer π ν n (n+1) i σ| ≤ c.C * arm ν (2^n) := by
  have h₁ := c.terminal_move hπ hr hL i σ
  have h₂ := c.center (anchor π i).val (2^n) σ (by positivity)
  have h₃ : ((r : ℝ) / (2 : ℝ)^n)^c.ζ ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr
      (by exact_mod_cast (c.strict hr hL).le)) c.gain.le
  have hc := c.pos
  have ha := arm_pos ν (2^n)
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ c.C / 2)) ha.le
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁, h₂, h₄]

theorem layer_before {π : ↥D → κ}
    (hk : k ≤ n) (i : ↥D) (σ : SpinConfiguration) :
    |layer π ν n k i σ| ≤ Gibbs.gridEnvelope ν c.C k := by
  cases k with
  | zero =>
    change |spinValue σ i.val| ≤ c.C * arm ν 1
    rw [show |spinValue σ i.val| = 1 from spin_abs σ i.val]
    exact c.raw
  | succ k =>
    have he := (Nat.lt_of_succ_le hk).ne
    simp only [layer, Replica.center, ite_eq_right he, Gibbs.gridEnvelope, Nat.add_sub_cancel]
    exact (c.center i.val (2^k) σ (by positivity)).trans
      (mul_le_mul_of_nonneg_right (half_le_self c.pos.le) (arm_pos ν _).le)

theorem layer_after (hπ : Fits π r) (hr : 0 < r) (hL : c.B * r ≤ 2^n)
    (hk : k ≤ n) (i : ↥D) (σ : SpinConfiguration) :
    |layer π ν n (k+1) i σ| ≤ Gibbs.gridEnvelope ν c.C k := by
  have hq : arm ν (2^k) ≤ arm ν (2^(k-1)) :=
    arm_anti ν (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq c.pos.le)
  rcases hk.eq_or_lt with e | h
  · subst k
    exact c.terminal_bound hπ hr hL i σ
  simp only [layer, Replica.center, ite_eq_right h.ne]
  exact (c.center i.val (2^k) σ (by positivity)).trans
    (mul_le_mul_of_nonneg_right (half_le_self c.pos.le) (arm_pos ν _).le)

theorem terminal_regular (hπ : Fits π r) (hr : 0 < r) (hL : c.B * r ≤ 2^n)
    (i j : ↥D) (hij : π i = π j) (ω : Pattern (ambient π n)) :
    |table π ν n (n+1) i ω - table π ν n (n+1) j ω| ≤
      ((r : ℝ) / (2 : ℝ)^n)^c.ζ * Gibbs.gridEnvelope ν c.C n := by
  let σ := extendSpin (ambient π n) ω
  have hi := c.terminal_move hπ hr hL i σ
  have hj := c.terminal_move hπ hr hL j σ
  rw [anchor_eq π hij] at hi
  have hq : arm ν (2^n) ≤ arm ν (2^(n-1)) :=
    arm_anti ν (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1))
  have hc := c.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hc.le)
    (by positivity : 0 ≤ ((r : ℝ) / (2 : ℝ)^n)^c.ζ))
  change |layer π ν n (n+1) i σ - layer π ν n (n+1) j σ| ≤ _
  rw [abs_le] at hi hj ⊢
  constructor <;> linarith only [hi, hj]

/-- The original spin predictions supply all the data required by the
finite colored step bound. -/
def step (hπ : Fits π r) (hr : 0 < r) (hL : c.B * r ≤ 2^n)
    (hk : k ≤ n) {V x : ℝ} (hsize : ((2^k : ℕ) : ℝ)^3 ≤ V * x^3) :
    PredictorStep (atom ν (ambient π n)) (table π ν n 0) (table π ν n k)
      (table π ν n (k+1)) GridColor.Color
      ↥(GridColor.blocks (fun i : ↥D => i.val) (4 * 2^k)) (Pattern (ambient π n))
      V 8 x (Gibbs.gridEnvelope ν c.C k) :=
  predictor_step (ambient_contains π n) (by positivity)
    (previous_local ν hπ (c.strict hr hL) hk) (layer_local ν hπ (c.strict hr hL) hk)
    hsize (c.layer_before (π := π) hk) (c.layer_after hπ hr hL hk)

end Control
end StressTensor.Affine.Replica
end
