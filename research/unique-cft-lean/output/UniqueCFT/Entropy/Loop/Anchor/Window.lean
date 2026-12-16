module

public import UniqueCFT.Entropy.Loop.Arm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Average over auxiliary tangent radii without moving the prescribed
sample law. The containing radius window includes both the auxiliary
and the physical labels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor

open Set Real MeasureTheory

variable {S : Finset Site → ℝ} {M a c b L u E D t P : ℝ}

theorem extend (hs : StripEntropy S M) (ha : 0 < a) (hu : 0 < u)
    (hl : a ≤ u) (hr : 2*u ≤ c) (hL : 0 ≤ L)
    (he : 0 ≤ E) (hd : 0 ≤ D)
    (hb : ∀ v ∈ Icc u (2*u), P ≤ E + D * excess S (exp t * v) (L * exp t)) :
    P ≤ (E + D/u) * (1 + ∫ v in a..c, excess S (exp t * v) (L * exp t)) := by
  let f (v : ℝ) := excess S (exp t * v) (L * exp t)
  have hm : u ≤ 2*u := by linarith only [hu]
  have hac := hl.trans (hm.trans hr)
  have hi : IntervalIntegrable f volume a c := hs.integrable_arm ha hac hL t
  have hj : IntervalIntegrable f volume u (2*u) := hs.integrable_arm hu hm hL t
  have hn (v : ℝ) : 0 ≤ f v :=
    excess_nonneg hs.submod hs.translate hs.nonneg _ (mul_nonneg hL (exp_pos t).le)
  have hw := intervalIntegral.integral_mono_interval hl hm hr (.of_forall hn) hi
  have hp := intervalIntegral.integral_mono_on hm (intervalIntegrable_const (c := P))
    ((intervalIntegrable_const (c := E)).add (hj.const_mul D)) hb
  rw [intervalIntegral.integral_add intervalIntegrable_const (hj.const_mul D),
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,
    intervalIntegral.integral_const_mul,show 2*u-u = u by ring] at hp
  have heq : 0 ≤ ∫ v in a..c, f v := intervalIntegral.integral_nonneg hac (fun v _ => hn v)
  change P ≤ (E + D/u) * (1 + ∫ v in a..c, f v)
  rw [add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hu]
  linarith only [hp,mul_le_mul_of_nonneg_left hw hd,hd,mul_nonneg (mul_nonneg he heq) hu.le]

end UniqueCFT.Entropy.Sweep.Anchor
end
