module

public import UniqueCFT.Analysis.Rigidity.Ward.ShellLimit
import Mathlib.Tactic.Positivity

/-! Uniformly small remainders after a fixed normalized difference
operator. A single operator suffices for any finite number of slots,
any compact set of configurations, and both sides of the differentiated
Ward equation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Set Filter Finset
open scoped Topology

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set X} {r : ℝ} {u v : X → ℕ → V} {l : List ℝ}

def Small (S : Set X) (r : ℝ) (u : X → ℕ → V) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, ‖u x n‖ ≤ C*r^n

def Removable (S : Set X) (r : ℝ) (u : X → ℕ → V) : Prop :=
  ∃ l : List ℝ, 1 ∉ l ∧ Small S r (fun x => average l (u x))

theorem Small.removable (hu : Small S r u) : Removable S r u := ⟨[],by simp,hu⟩

omit [NormedSpace ℝ V] in
theorem Small.zero (S : Set X) (r : ℝ) : Small S r (0 : X → ℕ → V) :=
  ⟨0,le_rfl,Eventually.of_forall fun _ _ _ => by simp⟩

omit [NormedSpace ℝ V] in
theorem Small.add (hu : Small S r u) (hv : Small S r v) : Small S r (u+v) := by
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨D,hD,g⟩ := hv
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h,g] with n hn gn x hx
  rw [Pi.add_apply,Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hn x hx) (gn x hx))

theorem Small.filtered (hu : Small S r u) (hr : 0 ≤ r) (l : List ℝ) :
    Small S r (fun x => average l (u x)) := by
  obtain ⟨_,hC,h⟩ := hu
  exact average_geometric l hr hC h

omit [NormedSpace ℝ V] in
theorem Small.power {C : ℝ} {m : ℕ} (hr : r ∈ Set.Ico 0 1) (hm : 0 < m) (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, ‖u x n‖ ≤ C*(r^n)^m) : Small S r u := by
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn x hx
  exact (hn x hx).trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one (pow_nonneg hr.1 n) (pow_le_one₀ hr.1 hr.2.le) hm).trans_eq
      (pow_one _)) hC)

omit [NormedSpace ℝ V] in
theorem Small.uniform (hu : Small S r u) (hr : r ∈ Set.Ico 0 1) :
    TendstoUniformlyOn (fun n x => u x n) 0 atTop S := by
  obtain ⟨C,_,h⟩ := hu
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2).const_mul C
  rw [mul_zero] at ht
  filter_upwards [h,ht.eventually (gt_mem_nhds hε)] with n hn he x hx
  rw [Pi.zero_apply,dist_zero_left]
  exact (hn x hx).trans_lt he

theorem Removable.add (hu : Removable S r u) (hv : Removable S r v) (hr : 0 ≤ r) :
    Removable S r (u+v) := by
  obtain ⟨l,hl,h⟩ := hu
  obtain ⟨k,hk,g⟩ := hv
  refine ⟨l++k,by simp [hl,hk],?_⟩
  have he : (fun x => average (l++k) ((u+v) x)) =
      (fun x => average k (average l (u x))) + (fun x => average l (average k (v x))) := by
    funext x
    rw [Pi.add_apply,Pi.add_apply,map_add,average_append,average_append,average_commute k l (v x)]
  rw [he]
  exact (h.filtered hr k).add (g.filtered hr l)

theorem Removable.smul (hu : Removable S r u) {f : X → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ x ∈ S, ‖f x‖ ≤ B) :
    Removable S r (fun x => f x • u x) := by
  obtain ⟨l,hl,C,hC,h⟩ := hu
  refine ⟨l,hl,B*C,mul_nonneg hB hC,?_⟩
  filter_upwards [h] with n hn x hx
  rw [map_smul,Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul (hf x hx) (hn x hx) (norm_nonneg _) hB

theorem Removable.neg (hu : Removable S r u) : Removable S r (-u) := by
  obtain ⟨l,hl,C,hC,h⟩ := hu
  refine ⟨l,hl,C,hC,?_⟩
  filter_upwards [h] with n hn x hx
  rw [Pi.neg_apply,map_neg,Pi.neg_apply,norm_neg]
  exact hn x hx

theorem Removable.sub (hu : Removable S r u) (hv : Removable S r v) (hr : 0 ≤ r) :
    Removable S r (u-v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg hr

theorem Removable.sum {ι : Type*} {s : Finset ι} {U : ι → X → ℕ → V}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, Removable S r (U i)) : Removable S r (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact (Small.zero S r).removable
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self i _)).add (ih fun j hj => h j (mem_insert_of_mem hj)) hr

theorem Removable.channel {q : ℝ} {m : ℕ} (hq : q ≠ 1)
    (h : ∀ x ∈ S, Order q m (u x)) : Removable S r u := by
  refine ⟨List.replicate m q,by simp [List.mem_replicate,hq.symm],0,le_rfl,?_⟩
  exact Eventually.of_forall fun n x hx => by simp [(h x hx).removed]

theorem Removable.primitive [CompleteSpace V] (hr : r ∈ Set.Ico 0 1)
    (h : Removable S r (fun x => difference 1 (u x))) :
    ∃ l : List ℝ, 1 ∉ l ∧ ∃ g : X → V,
      TendstoUniformlyOn (fun n x => average l (u x) n) g atTop S := by
  obtain ⟨l,hl,_,_,h⟩ := h
  exact ⟨l,hl,average_uniform hr h⟩

end UniqueCFT.Rigidity.Ward
end
