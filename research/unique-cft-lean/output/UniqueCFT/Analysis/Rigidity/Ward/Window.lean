module

public import UniqueCFT.Analysis.Rigidity.Ward.Difference
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Order.Archimedean

/-! A finite list of shifts removes arbitrarily many nonresonant
orders, uniformly in any auxiliary parameters. Every shift has a
fixed finite displacement, so all equations may use the same
lattice cutoff radius at each scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter
open scoped Topology

variable {ι : Type*} {s : Finset ι} {q : ι → ℝ} {m : ι → ℕ} {l : List ℝ}

structure Window (s : Finset ι) (q : ι → ℝ) (m : ι → ℕ) (l : List ℝ) : Prop where
  clean : 1 ∉ l
  blocks : ∀ i ∈ s, ∃ a b, l = a ++ List.replicate (m i) (q i) ++ b

theorem window_exists (s : Finset ι) (q : ι → ℝ) (m : ι → ℕ)
    (h : ∀ i ∈ s, q i ≠ 1) : ∃ l, Window s q m l := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨l,hl⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨List.replicate (m i) (q i) ++ l,?_,?_⟩
    · have hi := (h i (Finset.mem_insert_self i s)).symm
      simp [List.mem_replicate,hi,hl.clean]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨[],l,rfl⟩
    obtain ⟨a,b,he⟩ := hl.blocks j hj
    exact ⟨List.replicate (m i) (q i) ++ a,b,by simp [he]⟩

section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem Window.removed (h : Window s q m l) {i : ι} (hi : i ∈ s)
    {u : ℕ → V} (hu : Order (q i) (m i) u) : average l u = 0 := by
  obtain ⟨a,b,rfl⟩ := h.blocks i hi
  rw [average_append,average_append,(hu.average a).removed,map_zero]

theorem Window.sum_removed (h : Window s q m l)
    {u : ι → ℕ → V} (hu : ∀ i ∈ s, Order (q i) (m i) (u i)) :
    average l (∑ i ∈ s, u i) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h.removed hi (hu i hi)

theorem average_const (hl : 1 ∉ l) (v : V) :
    average l (fun _ => v) = fun _ => v := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨hr,hl⟩ := not_or.mp (mt List.mem_cons.mpr hl)
    rw [average_cons,show difference r (fun _ => v) = (1-r) • (fun _ : ℕ => v) by
      ext n; rw [difference_apply,Pi.smul_apply,sub_smul,one_smul],
      inv_smul_smul₀ (sub_ne_zero.mpr hr),ih hl]

end Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem average_tendsto {α : Type*} {f : Filter α} {u : α → ℕ → V} {v : V}
    (hl : 1 ∉ l) (hu : ∀ j, Tendsto (fun a => u a j) f (𝓝 v)) :
    ∀ j, Tendsto (fun a => average l (u a) j) f (𝓝 v) := by
  induction l generalizing u with
  | nil => exact hu
  | cons r l ih =>
    obtain ⟨hr,hl⟩ := not_or.mp (mt List.mem_cons.mpr hl)
    refine ih (u := fun a => (1-r)⁻¹ • difference r (u a)) hl fun j => ?_
    have h := ((hu (j+1)).sub ((hu j).const_smul r)).const_smul (1-r)⁻¹
    rw [show v - r • v = (1-r) • v by rw [sub_smul,one_smul],
      inv_smul_smul₀ (sub_ne_zero.mpr hr)] at h
    exact h

theorem average_limit {u : ℕ → V} {v : V}
    (hl : 1 ∉ l) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (average l u) atTop (𝓝 v) := by
  induction l generalizing u with
  | nil => exact hu
  | cons r l ih =>
    obtain ⟨hr,hl⟩ := not_or.mp (mt List.mem_cons.mpr hl)
    rw [average_cons]
    apply ih hl
    have h := ((hu.comp (tendsto_add_atTop_nat 1)).sub (hu.const_smul r)).const_smul (1-r)⁻¹
    rw [show v - r • v = (1-r) • v by rw [sub_smul,one_smul],
      inv_smul_smul₀ (sub_ne_zero.mpr hr)] at h
    exact h

theorem Order.vanish {u : ℕ → V} {d : ℕ} (h : Order 1 d u)
    (ht : Tendsto u atTop (𝓝 0)) : u = 0 := by
  induction d generalizing u with
  | zero => exact Order.zero.mp h
  | succ d ih =>
    have hz : difference 1 u = 0 := by
      apply ih (Order.succ.mp h)
      have he := (ht.comp (tendsto_add_atTop_nat 1)).sub (ht.const_smul (1:ℝ))
      rw [smul_zero,sub_zero] at he
      exact he
    have he : u = fun _ => u 0 := by
      ext j
      induction j with
      | zero => rfl
      | succ j ih =>
        have hj := congrFun hz j
        rw [difference_apply,one_smul,Pi.zero_apply,sub_eq_zero] at hj
        exact hj.trans ih
    rw [he] at ht ⊢
    have hu : u 0 = 0 := tendsto_nhds_unique tendsto_const_nhds ht
    rw [hu]
    rfl

theorem principal_zero {u : ι → ℕ → V} {v : ℕ → V} {d : ℕ}
    (hq : ∀ i ∈ s, q i ≠ 1) (hu : ∀ i ∈ s, Order (q i) (m i) (u i))
    (hv : Order 1 d v) (ht : Tendsto (v + ∑ i ∈ s, u i) atTop (𝓝 0)) :
    v = 0 := by
  obtain ⟨l,hl⟩ := window_exists s q m hq
  have he := average_limit hl.clean ht
  rw [map_add, hl.sum_removed hu,add_zero] at he
  exact hv.average_injective hl.clean ((hv.average l).vanish he)

end UniqueCFT.Rigidity.Ward
end
