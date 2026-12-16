module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Error of a backward readout on a finite segment. A maximum principle
for the weighted two-component residual avoids summing two Green kernels.
The estimate depends only on the initial center-stable component and a
decaying right boundary term. -/

@[expose] public section
namespace UniqueCFT.Selection

/-- Iterating the backward contraction with an arbitrary forcing sequence. -/
theorem backward_error_sum {e r : ℕ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) {i m : ℕ} (him : i ≤ m)
    (h : ∀ n, i ≤ n → n < m → e n ≤ θ * e (n + 1) + r n) :
    e i ≤ θ ^ (m - i) * e m + ∑ j ∈ Finset.Ico i m, θ ^ (j - i) * r j := by
  refine Nat.decreasingInduction' (motive := fun k => e k ≤
    θ ^ (m - k) * e m + ∑ j ∈ Finset.Ico k m, θ ^ (j - k) * r j) ?_ him (by simp)
  intro n hnm hin ih
  refine (h n hin hnm).trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih hθ) _).trans_eq ?_)
  rw [Finset.sum_eq_sum_Ico_succ_bot hnm, Nat.sub_self, pow_zero, one_mul, mul_add,
    Finset.mul_sum, show m - n = m - (n + 1) + 1 by omega, pow_succ', mul_assoc]
  have heq : ∑ j ∈ Finset.Ico (n + 1) m, θ * (θ ^ (j - (n + 1)) * r j) =
      ∑ j ∈ Finset.Ico (n + 1) m, θ ^ (j - n) * r j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_Ico.mp hj).1
    rw [show j - n = j - (n + 1) + 1 by omega, pow_succ', mul_assoc]
  rw [heq]
  ac_rfl

/-- Norms of the two components of the residual and the discrepancy
between the actual and frozen local readings. -/
structure PosteriorState where
  stable : ℝ
  unstable : ℝ
  error : ℝ
  stable_nonneg : 0 ≤ stable
  unstable_nonneg : 0 ≤ unstable
  error_nonneg : 0 ≤ error

namespace PosteriorState

def size (x : PosteriorState) : ℝ := max x.stable x.unstable

theorem size_nonneg (x : PosteriorState) : 0 ≤ x.size :=
  x.stable_nonneg.trans (le_max_left _ _)

end PosteriorState

/-- A backward contraction θ, an inverse unstable contraction γ and
a weight τ strictly between these contraction rates and one. -/
structure PosteriorControl where
  θ : ℝ
  γ : ℝ
  τ : ℝ
  ε : ℝ
  C : ℝ
  pos : 0 ≤ θ
  rate : θ < τ
  unstable : 0 ≤ γ
  small : 0 ≤ ε
  gain : 0 ≤ C
  forward : τ * (1 + ε) < 1
  backward : γ + τ * ε < τ

namespace PosteriorControl

variable (d : PosteriorControl)

theorem τ_pos : 0 < d.τ := d.pos.trans_lt d.rate

theorem τ_lt_one : d.τ < 1 := by
  linarith only [d.forward, mul_nonneg d.τ_pos.le d.small]

/-- One forward bound, one inverse bound and a contraction for the
posterior discrepancy with forcing proportional to the step size. -/
structure Step (x y : PosteriorState) : Prop where
  stable : y.stable ≤ x.stable + d.ε * x.size
  unstable : x.unstable ≤ d.γ * y.unstable + d.ε * x.size
  readout : x.error ≤ d.θ * y.error + d.C * x.size

variable {q : ℕ → PosteriorState} {i m : ℕ}

/-- A positive maximum of the weighted residual cannot occur at an
interior index. The stable component is controlled from the left and
the unstable component from the right. -/
theorem weighted_size (him : i ≤ m) (h : ∀ n, i ≤ n → n < m → d.Step (q n) (q (n + 1)))
    (j : ℕ) (hij : i ≤ j) (hjm : j ≤ m) :
    d.τ ^ (j - i) * (q j).size ≤ max (q i).stable (d.τ ^ (m - i) * (q m).unstable) := by
  let w := fun n => d.τ ^ (n - i)
  have hw (n : ℕ) : 0 ≤ w n := pow_nonneg d.τ_pos.le _
  have hs (n : ℕ) (hn : i ≤ n) : w (n + 1) = w n * d.τ := by
    simp only [w, Nat.succ_sub hn, pow_succ]
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (Finset.Icc i m)
    (fun n => w n * (q n).size) (Finset.nonempty_Icc.mpr him)
  obtain ⟨hin, hnm⟩ := Finset.mem_Icc.mp hn
  apply (hmax j (Finset.mem_Icc.mpr ⟨hij, hjm⟩)).trans
  by_contra! hbad
  have hpos := (q i).stable_nonneg.trans_lt ((le_max_left _ _).trans_lt hbad)
  rcases max_choice (q n).stable (q n).unstable with hst | hun
  · have hne : i ≠ n := by
      rintro rfl
      simp only [w, PosteriorState.size, hst, Nat.sub_self, pow_zero, one_mul] at hbad
      exact hbad.not_ge (le_max_left _ _)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hle := hmax a (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hstep := (h a (by omega) (by omega)).stable
    have hsize : (q (a + 1)).size ≤ (1 + d.ε) * (q a).size := by
      rw [show (q (a + 1)).size = _ from hst, add_mul, one_mul]
      exact hstep.trans (add_le_add_left (le_max_left _ _) _)
    have hcomp := (mul_le_mul_of_nonneg_left hsize (hw (a + 1)))
    rw [hs a (by omega)] at hcomp
    have hup := mul_le_mul_of_nonneg_left hle
      (mul_nonneg d.τ_pos.le (add_nonneg zero_le_one d.small))
    have hlt := mul_lt_of_lt_one_left hpos d.forward
    rw [hs a (by omega)] at hup hlt
    linarith only [hcomp, hup, hlt]
  · have hne : n ≠ m := by
      rintro rfl
      rw [show (q n).size = _ from hun] at hbad
      exact hbad.not_ge (le_max_right _ _)
    have hle := hmax (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hstep := (h n hin (by omega)).unstable
    have hsize : (q n).size ≤ d.γ * (q (n + 1)).size + d.ε * (q n).size := by
      apply le_trans _ (add_le_add_left
        (mul_le_mul_of_nonneg_left (le_max_right _ _) d.unstable) _)
      exact (show (q n).size = _ from hun).le.trans hstep
    have hcomp := mul_le_mul_of_nonneg_left hsize (hw (n + 1))
    rw [hs n hin] at hle hcomp
    have hup := mul_le_mul_of_nonneg_left hle d.unstable
    have hlt := mul_lt_mul_of_pos_right d.backward hpos
    linarith only [hcomp, hup, hlt]

/-- The geometric amplification, independent of the length of the segment. -/
noncomputable def amplification : ℝ := d.τ * d.C / (d.τ - d.θ)

theorem amplification_nonneg : 0 ≤ d.amplification :=
  div_nonneg (mul_nonneg d.τ_pos.le d.gain) (sub_nonneg.mpr d.rate.le)

theorem amplification_eq :
    d.θ * d.amplification + d.τ * d.C = d.τ * d.amplification := by
  have h : d.amplification * (d.τ - d.θ) = d.τ * d.C :=
    div_mul_cancel₀ _ (sub_pos.mpr d.rate).ne'
  linarith only [h]

/-- The discrepancy is controlled by a near-end residual and an
exponentially attenuated terminal residual and terminal discrepancy. -/
theorem error_bound (him : i ≤ m) (h : ∀ n, i ≤ n → n < m → d.Step (q n) (q (n + 1))) :
    (q i).error ≤ d.τ ^ (m - i) * (q m).error +
      d.amplification * max (q i).stable (d.τ ^ (m - i) * (q m).unstable) := by
  let R := max (q i).stable (d.τ ^ (m - i) * (q m).unstable)
  let z := d.τ ^ (m - i) * (q m).error
  have hz : 0 ≤ z := mul_nonneg (pow_nonneg d.τ_pos.le _) (q m).error_nonneg
  have hR : 0 ≤ R := (q i).stable_nonneg.trans (le_max_left _ _)
  have hbound : d.τ ^ (i - i) * (q i).error ≤ z + d.amplification * R := by
    refine Nat.decreasingInduction' (motive := fun n =>
      d.τ ^ (n - i) * (q n).error ≤ z + d.amplification * R) ?_ him
      (le_add_of_nonneg_right (mul_nonneg d.amplification_nonneg hR))
    intro n hnm hin ih
    have hu := mul_le_mul_of_nonneg_left ih d.pos
    have hv := mul_le_mul_of_nonneg_left (d.weighted_size him h n hin hnm.le)
      (mul_nonneg d.τ_pos.le d.gain)
    have hw := mul_le_mul_of_nonneg_left (h n hin hnm).readout
      (pow_nonneg d.τ_pos.le (n + 1 - i))
    have hcoef := congrArg (fun x => x * R) d.amplification_eq
    rw [Nat.succ_sub hin, pow_succ] at hu hw
    apply le_of_mul_le_mul_left _ d.τ_pos
    change d.τ * d.C * _ ≤ d.τ * d.C * R at hv
    linarith only [hu, hv, hw, hcoef, mul_le_mul_of_nonneg_right d.rate.le hz]
  simpa only [Nat.sub_self, pow_zero, one_mul, R, z] using hbound

end PosteriorControl
end UniqueCFT.Selection
