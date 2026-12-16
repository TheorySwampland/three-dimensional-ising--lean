module

public import UniqueCFT.Analysis.Rigidity.Profile.Sampling
public import UniqueCFT.Analysis.Rigidity.Profile.ConfigMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For an approaching pair, use mesh factor H = T^(d+1).
The separation in lattice units is then of order T. Every
sufficiently small distance admits such a scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

open Set Filter
open scoped Topology

variable {b d k N : ℕ} {u : ℝ}

def level (d k : ℕ) := k*(d+1)

theorem level_pow (b d k : ℕ) :
    (b:ℝ)^level d k = ((b:ℝ)^k)^(d+1) := pow_mul _ _ _

theorem choose_scale (hb : 2 ≤ b) (hd : 0 < d) (N : ℕ) :
    ∃ r > (0:ℝ), ∀ u, 0 < u → u ≤ r → ∃ k ≥ N,
      (b:ℝ)^k ≤ (b:ℝ)^level d k*u ∧ (b:ℝ)^level d k*u ≤ (b:ℝ)^d*(b:ℝ)^k := by
  let a := ((b:ℝ)^d)⁻¹
  have hp := base_pos hb
  have ha : 0 < a := by unfold a; positivity
  have hl : a < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (base_one hb) hd.ne')
  refine ⟨a^N,pow_pos ha N,fun u hu hr => ?_⟩
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near_of_lt_one hu
    (hr.trans (pow_le_one₀ ha.le hl.le)) ha hl
  have hk : N ≤ j+1 := by
    by_contra! h
    exact hj.not_ge (hr.trans (pow_le_pow_of_le_one ha.le hl.le h.le))
  refine ⟨j+1,hk,?_⟩
  have hv (n : ℕ) : a^n = (((b:ℝ)^n)^d)⁻¹ := by
    unfold a
    rw [inv_pow,←pow_mul,←pow_mul,Nat.mul_comm]
  rw [hv] at hj
  rw [hv] at hj'
  rw [← one_div] at hj hj'
  have h₁ := (div_lt_iff₀' (by positivity)).mp hj
  have h₂ := (le_div_iff₀' (by positivity)).mp hj'
  rw [level_pow,pow_succ' ((b:ℝ)^(j+1)) d]
  constructor
  · rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity) h₁.le
  have he : ((b:ℝ)^(j+1))^d * u ≤ (b:ℝ)^d := by
    rw [pow_succ',mul_pow,mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (by linarith only [h₂])
  rw [mul_assoc,mul_comm ((b:ℝ)^d)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

variable {ι V : Type*} {i : ι} {x : Config ι} {s : Vector} {y : Config (Option ι)}

def gap (i : ι) (y : Config (Option ι)) := place y none - place y (some i)

def radius (i : ι) (y : Config (Option ι)) := ‖gap i y‖

def insertAt (i : ι) (x : Config ι) (s : Vector) := extend x (place x i + s)

theorem gap_insert (i : ι) (x : Config ι) (s : Vector) : gap i (insertAt i x s) = s :=
  add_sub_cancel_left _ _

theorem radius_insert (i : ι) (x : Config ι) (s : Vector) :
    radius i (insertAt i x s) = ‖s‖ := congrArg norm (gap_insert i x s)

variable [Fintype ι]

theorem near_insert {v : ℝ} (h : dist y (insertAt i x s) ≤ v) :
    dist (drop y) x ≤ v ∧ |radius i y - ‖s‖| ≤ 2*v := by
  refine ⟨(dist_pi_le_iff (dist_nonneg.trans h)).mpr
    (fun j => (dist_le_pi_dist _ _ (some j.1,j.2)).trans h),?_⟩
  have ht := dist_dist_dist_le (place y none) (place y (some i))
    (place (insertAt i x s) none) (place (insertAt i x s) (some i))
  rw [Real.dist_eq,dist_eq_norm,dist_eq_norm (place (insertAt i x s) none)] at ht
  rw [←radius_insert i x s,two_mul]
  exact ht.trans (add_le_add ((place_dist_le _ _ _).trans h) ((place_dist_le _ _ _).trans h))

end UniqueCFT.Rigidity.Profile.Short
end
