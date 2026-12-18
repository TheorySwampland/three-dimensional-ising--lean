module

public import StressTensor.Ward.Remainder.Center
public import StressTensor.Contact.CoarseScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The velocity contributes n powers of the physical width. The
remote gain contributes e more. The auxiliary cutoff can grow slowly
enough for their product to beat the inverse volume of one cell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Remainder

open Filter QFTModel.Ising3D
open Contact (coarseCutoff coarseSide coarseSide_bounds)
open scoped Topology

variable {a B C e K M ω h : ℝ} {b s n : ℕ}

def exponent (n : ℕ) (e ω : ℝ) := n + e - 3 - ω * (n + 4 + e)

theorem choose_cutoff (he : 0 < e) (hn : 3 < (n:ℝ) + e) :
    ∃ ω : ℝ, 0 < ω ∧ ω < 1 ∧ 0 < exponent n e ω := by
  let u := ((n:ℝ)+e-3)/((n:ℝ)+4+e)
  have hp : 0 < (n:ℝ)+4+e := by positivity
  have hu : 0 < u := div_pos (sub_pos.mpr hn) hp
  have ht := lt_min (show (0:ℝ) < 1 by norm_num) hu
  obtain ⟨ω,hω,hs⟩ := exists_between ht
  refine ⟨ω,hω,hs.trans_le (min_le_left _ _),?_⟩
  exact sub_pos.mpr ((lt_div_iff₀ hp).mp (hs.trans_le (min_le_right _ _)))

def factor (C K B e : ℝ) (n b : ℕ) :=
  (2*C*(1+K*cost e))*B * (2:ℝ)^n * (2*(b:ℝ))^e

theorem factor_nonneg (hc : 0 < C) (hK : 0 < K) (hB : 0 < B) (hu : e < 9/4)
    (n b : ℕ) : 0 ≤ factor C K B e n b := by
  have ht := cost_pos hu
  unfold factor
  positivity

theorem width_bounds (ha : 0 < a) (hh : 2 ≤ h*a⁻¹) :
    h/2 ≤ a*coarseSide h a⁻¹ ∧ a*coarseSide h a⁻¹ ≤ 2*h := by
  obtain ⟨h₁,h₂⟩ := coarseSide_bounds hh
  constructor
  · exact (show h/2 = a*(h*a⁻¹/2) by field_simp).trans_le
      (mul_le_mul_of_nonneg_left h₁ ha.le)
  exact (mul_le_mul_of_nonneg_left h₂ ha.le).trans_eq (by field_simp)

theorem physical_reach (ha : 0 < a) (hM : 0 < M) (hw : a*s ≤ 2*h) (b : ℕ) :
    a*reach b s M ≤ (2*b)*(M*h) := by
  refine (mul_le_mul_of_nonneg_left (reach_le hM b s) ha.le).trans ?_
  rw [show a*((b:ℝ)*(s*M)) = (b*M)*(a*s) by ring]
  exact (mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ b*M)).trans_eq (by ring)

theorem power_eq (hh : 0 < h) (n : ℕ) (e ω : ℝ) :
    coarseCutoff ω h ^ (n+4) * h^n * (coarseCutoff ω h*h)^e =
      h^3 * h^(exponent n e ω) := by
  rw [← Real.rpow_natCast (coarseCutoff ω h), ← Real.rpow_natCast h n,
    coarseCutoff,← Real.rpow_mul hh.le, ← Real.rpow_add_one hh.ne',
    ← Real.rpow_mul hh.le, ← Real.rpow_add hh,← Real.rpow_add hh,
    ← Real.rpow_ofNat h 3,← Real.rpow_add hh]
  congr 1
  unfold exponent
  push_cast
  ring

theorem center_power (hc : 0 < C) (hK : 0 < K) (hB : 0 < B)
    (he : 0 < e) (hu : e < 9/4) (ha : 0 < a) (hh : 0 < h)
    (hw : a*s ≤ 2*h) (n b : ℕ) (ω : ℝ) :
    h^4*C + (2*C*(1+K*cost e)) * (B * coarseCutoff ω h ^ (n+4) * (a*s)^n) *
        (a*reach b s (coarseCutoff ω h))^e ≤
      h^3 * (C*h + factor C K B e n b * h^(exponent n e ω)) := by
  let M := coarseCutoff ω h
  have hM : 0 < M := Real.rpow_pos_of_pos hh _
  have ht := cost_pos hu
  have h₁ : (a*s)^n ≤ (2*h)^n := pow_le_pow_left₀ (by positivity) hw n
  have h₂ : (a*reach b s M)^e ≤ ((2*b)*(M*h))^e :=
    Real.rpow_le_rpow (by positivity) (physical_reach ha hM hw b) he.le
  calc
    _ ≤ h^4*C + (2*C*(1+K*cost e)) * (B * M ^ (n+4) * (2*h)^n) *
        ((2*b)*(M*h))^e := by
      change h^4*C + (2*C*(1+K*cost e)) * (B * M ^ (n+4) * (a*s)^n) *
        (a*reach b s M)^e ≤ _
      exact add_le_add_right (mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)) h₂
        (by positivity) (by positivity)) _
    _ = h^4*C + factor C K B e n b * (M^(n+4)*h^n*(M*h)^e) := by
      rw [mul_pow,Real.mul_rpow (by positivity : (0:ℝ) ≤ 2*b) (by positivity : 0 ≤ M*h)]
      unfold factor
      ring
    _ = _ := by rw [power_eq hh]; ring

end StressTensor.Ward.Remainder
end
