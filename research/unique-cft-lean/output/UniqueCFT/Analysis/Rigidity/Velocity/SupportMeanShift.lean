module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A mesh average for two families of support numbers. The loss
from translating the mesh is confined to its two ends and is
quadratic in the displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.SupportMean

open Filter Set Finset
open scoped Topology

variable {D R : ℝ} {m n : ℕ}

private theorem shifted_sum (A B : ℕ → ℝ) (hn : 0 < n) (hm : m ≤ n)
    (hD : 0 < D) (hR : D ≤ R) (hw : (m:ℝ)*R ≤ n*D/8)
    (hA : ∀ i < n, A i ≤ D*R) (hB : ∀ i < n, -(D*R) ≤ B i)
    (h : ∀ i < n-m, D^2 ≤ B (m+i) - A i) :
    D^2/2 ≤ (n:ℝ)⁻¹ * (∑ i ∈ range n, B i) - (n:ℝ)⁻¹ * (∑ i ∈ range n, A i) := by
  have ha : (∑ i ∈ range m, A (n-m+i)) ≤ m*(D*R) := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s := range m) (g := fun _ => D*R) (f := fun i => A (n-m+i))
        (fun i hi => hA _ (by simp only [Finset.mem_range] at hi; omega)))
  have hb : (m:ℝ)*(-(D*R)) ≤ ∑ i ∈ range m, B i := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s := range m) (f := fun _ => -(D*R)) (g := B)
        (fun i hi => hB _ ((Finset.mem_range.mp hi).trans_le hm)))
  have ht : ((n:ℝ)-m)*D^2 ≤ (∑ i ∈ range (n-m), B (m+i)) - ∑ i ∈ range (n-m), A i := by
    simpa only [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,Nat.cast_sub hm] using
      (sum_le_sum (s := range (n-m)) (f := fun _ => D^2) (g := fun i => B (m+i)-A i)
        (fun i hi => h i (Finset.mem_range.mp hi)))
  have ea := sum_range_add A (n-m) m
  have eb := sum_range_add B m (n-m)
  rw [Nat.sub_add_cancel hm] at ea
  rw [Nat.add_sub_of_le hm] at eb
  have hd := mul_le_mul_of_nonneg_left hR (mul_nonneg (Nat.cast_nonneg m) hD.le)
  have hu := mul_le_mul_of_nonneg_right hw hD.le
  rw [← mul_sub,le_inv_mul_iff₀ (Nat.cast_pos.mpr hn),ea,eb]
  linarith only [ha,hb,ht,hd,hu,mul_pos (Nat.cast_pos.mpr hn : (0:ℝ)<n) (sq_pos_of_pos hD)]

theorem node_mem {i : ℕ} (hi : i < n) : (i:ℝ)/n ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity,(div_le_one (Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hi))).mpr
    (by exact_mod_cast hi.le)⟩

theorem compare (A B : ℝ → ℝ) (hD : 0 < D) (hR : D ≤ R)
    (hA : ∀ t ∈ Icc (0:ℝ) 1, A t ≤ D*R) (hB : ∀ t ∈ Icc (0:ℝ) 1, -(D*R) ≤ B t)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc t 1, D ≤ 16*R*(s-t) → D^2 ≤ B s - A t) :
    ∀ᶠ n : ℕ in atTop, D^2/2 ≤
      (n:ℝ)⁻¹ * (∑ i ∈ range n, B (i/(n:ℝ))) - (n:ℝ)⁻¹ * (∑ i ∈ range n, A (i/(n:ℝ))) := by
  have hr := hD.trans_le hR
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (16*R/D))
  filter_upwards [eventually_gt_atTop 0,ht] with n hn hn'
  have h₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let m := ⌈(n:ℝ)*D/(16*R)⌉₊
  have hh : 1 ≤ (n:ℝ)*D/(16*R) := (one_le_div (by positivity)).mpr
    ((div_le_iff₀ hD).mp hn')
  have hm : m ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (by linarith only [hr,hR]) h₀.le))
  have hw : (m:ℝ)*R ≤ n*D/8 := by
    have hv : (m:ℝ) ≤ 2*((n:ℝ)*D/(16*R)) :=
      (Nat.ceil_lt_add_one (zero_le_one.trans hh)).le.trans (by linarith only [hh])
    calc
      _ ≤ 2*((n:ℝ)*D/(16*R))*R := mul_le_mul_of_nonneg_right hv hr.le
      _ = _ := by field_simp; ring
  refine shifted_sum (fun i => A (i/(n:ℝ))) (fun i => B (i/(n:ℝ))) hn hm hD hR hw
    (fun i hi => hA _ (node_mem hi)) (fun i hi => hB _ (node_mem hi)) ?_
  intro i hi
  have hi' : m+i < n := by omega
  refine h _ (node_mem (show i < n by omega)) _
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_left i m) h₀.le,(node_mem hi').2⟩ ?_
  have hu : (n:ℝ)*D ≤ m*(16*R) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  rw [← sub_div,Nat.cast_add,add_sub_cancel_right,← mul_div_assoc,le_div_iff₀ h₀]
  linarith only [hu]

end UniqueCFT.Rigidity.Velocity.SupportMean
end
