module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! The estimates on consecutive velocities imply a uniform rate
along the whole interpolated curve, also across the junctions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q R t s δ L : ℝ} {x : E} {U : ℕ → E → E}

private theorem piece_bound {A B : ℝ} {u v : E} (h : ‖v-u‖ ≤ L*(A-B))
    (hAB : B ≤ A) (a b : ℝ) :
    ‖interpolate a u v - interpolate b u v‖ ≤
      L*|(A-a*(A-B))-(A-b*(A-B))| := by
  rw [show interpolate a u v - interpolate b u v = (a-b) • (v-u) by
    unfold interpolate; module, norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq ?_
  rw [show A-a*(A-B)-(A-b*(A-B)) = (b-a)*(A-B) by ring,
    abs_mul,abs_sub_comm b,abs_of_nonneg (sub_nonneg.mpr hAB)]
  ring

private theorem curve_order {i j : ℕ} {a b : ℝ} {A : ℕ → ℝ} {v : ℕ → E}
    (hA : Antitone A) (hv : ∀ k, ‖v (k+1)-v k‖ ≤ L*(A k-A (k+1)))
    (hij : i ≤ j) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    ‖interpolate a (v i) (v (i+1))-interpolate b (v j) (v (j+1))‖ ≤
      L*|(A i-a*(A i-A (i+1)))-(A j-b*(A j-A (j+1)))| := by
  rcases hij.eq_or_lt with h|h
  · subst j
    exact piece_bound (hv _) (hA (Nat.le_succ _)) a b
  have hi := hA (Nat.le_succ i)
  have hj := hA (Nat.le_succ j)
  have ht := hA (show i+1 ≤ j from h)
  have hl := piece_bound (hv i) hi a 1
  have hr := piece_bound (hv j) hj 0 b
  rw [interpolate_one,one_mul,sub_sub_cancel] at hl
  rw [interpolate_zero,zero_mul,sub_zero] at hr
  have hp : A (i+1) ≤ A i-a*(A i-A (i+1)) := by
    linarith only [mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr hi)]
  have he : A j-b*(A j-A (j+1)) ≤ A j :=
    sub_le_self _ (mul_nonneg hb.1 (sub_nonneg.mpr hj))
  rw [abs_of_nonneg (sub_nonneg.mpr hp)] at hl
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at hr
  rw [abs_of_nonneg (sub_nonneg.mpr ((he.trans ht).trans hp))]
  have hm (k) (hk : i+1 ≤ k) : ‖v (i+1)-v k‖ ≤ L*(A (i+1)-A k) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      refine (norm_sub_le_norm_sub_add_norm_sub _ (v k) _).trans ?_
      rw [norm_sub_rev (v k) (v (k+1))]
      linarith only [ih,hv k]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (v (i+1)) _).trans ?_
  refine (add_le_add hl ((norm_sub_le_norm_sub_add_norm_sub _ (v j) _).trans
    (add_le_add (hm j h) hr))).trans_eq ?_
  ring

theorem curve_change (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R)
    (ht : t ∈ Ioc (0:ℝ) R) (hs : s ∈ Ioc (0:ℝ) R)
    (hm : ∀ i, ‖U (i+1) x - U i x‖ ≤ 2*(δ*(q^i*R))) :
    ‖curve q R U t x - curve q R U s x‖ ≤ 2*δ/(1-q)*|t-s| := by
  let A := fun i : ℕ => q^i * R
  let v := fun i : ℕ => U i x
  have hA : Antitone A := fun _ _ hij =>
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.1.le hq.2.le hij) hR.le
  have hv (i) : ‖v (i+1)-v i‖ ≤ 2*δ/(1-q)*(A i-A (i+1)) := by
    refine (hm i).trans_eq ?_
    have h := sub_pos.mpr hq.2
    unfold A
    rw [pow_succ]
    field_simp
  obtain ⟨i,a,ha,_,_,h₁,h₂⟩ := curve_piece hq hR ht U
  obtain ⟨j,b,hb,_,_,h₃,h₄⟩ := curve_piece hq hR hs U
  rw [h₂,h₄,h₁,h₃]
  rcases le_total i j with h|h
  · exact curve_order hA hv h ha hb
  rw [norm_sub_rev,abs_sub_comm]
  exact curve_order hA hv h hb ha

end UniqueCFT.Rigidity.Velocity.Pass
end
