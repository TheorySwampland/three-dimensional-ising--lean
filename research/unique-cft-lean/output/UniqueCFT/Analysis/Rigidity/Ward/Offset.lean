module

public import UniqueCFT.Analysis.Rigidity.Ward.DoubleShift

/-! A remainder that disappears upon averaging one of two fixed
scale offsets. The other offset and the growing scale may enter
arbitrarily into every nonresonant coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter
open scoped Topology

abbrev Offset (V : Type*) := ℕ → ℕ → ℕ → V

def transpose {V : Type*} (u : Offset V) : Offset V := fun k i j => u k j i

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u v : Offset V} {q : ℝ} {m : ℕ}

def Discard (u : Offset V) : Prop :=
  ∃ l : List ℝ, 1 ∉ l ∧ ∀ i j, Tendsto (fun k => average l (u k i) j) atTop (𝓝 0)

theorem Discard.small (h : ∀ i j, Tendsto (fun k => u k i j) atTop (𝓝 0)) :
    Discard u := ⟨[],by simp,h⟩

theorem Discard.zero : Discard (0 : Offset V) :=
  Discard.small (fun _ _ => tendsto_const_nhds)

theorem Discard.order (hq : q ≠ 1) (h : ∀ k i, Order q m (u k i)) : Discard u := by
  refine ⟨List.replicate m q,by simp [List.mem_replicate,hq.symm],fun i j => ?_⟩
  simp only [fun k => (h k i).removed,Pi.zero_apply,tendsto_const_nhds]

theorem Discard.tail (hq : q ≠ 1) (h : ∀ i, ∀ᶠ k in atTop, Order q m (u k i)) :
    Discard u := by
  refine ⟨List.replicate m q,by simp [List.mem_replicate,hq.symm],fun i j => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h i] with k hk
  rw [hk.removed]
  rfl

theorem Discard.add (hu : Discard u) (hv : Discard v) : Discard (u+v) := by
  obtain ⟨A,hA,ha⟩ := hu
  obtain ⟨B,hB,hb⟩ := hv
  refine ⟨A++B,by simp [hA,hB],fun i j => ?_⟩
  have h₁ := average_tendsto (u := fun k => average A (u k i)) hB (ha i) j
  have h₂ := average_tendsto (u := fun k => average B (v k i)) hA (hb i) j
  have h := h₁.add h₂
  rw [zero_add] at h
  refine h.congr fun k => ?_
  simp only [Pi.add_apply,map_add,average_append,average_commute B A (v k i)]

theorem Discard.neg (hu : Discard u) : Discard (-u) := by
  obtain ⟨A,hA,ha⟩ := hu
  refine ⟨A,hA,fun i j => ?_⟩
  simpa only [Pi.neg_apply,map_neg,neg_zero] using! (ha i j).neg

theorem Discard.sub (hu : Discard u) (hv : Discard v) : Discard (u-v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

theorem Discard.sum {ι : Type*} {s : Finset ι} {U : ι → Offset V}
    (h : ∀ i ∈ s, Discard (U i)) : Discard (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Discard.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Discard.approx (hv : Discard v)
    (h : ∀ i j, Tendsto (fun k => u k i j - v k i j) atTop (𝓝 0)) : Discard u := by
  have he : Discard (u-v) := Discard.small h
  simpa only [sub_add_cancel] using he.add hv

theorem average_map (L : V →L[ℝ] W) (l : List ℝ) (g : ℕ → V) :
    average l (L ∘ g) = L ∘ average l g := by
  induction l generalizing g with
  | nil => rfl
  | cons q l ih =>
    have he : (1-q)⁻¹ • difference q (L ∘ g) =
        L ∘ ((1-q)⁻¹ • difference q g) := by
      ext j
      simp only [Pi.smul_apply,Function.comp_apply,difference_apply,map_sub,map_smul]
    rw [average_cons,average_cons,he,ih]

theorem Discard.map (hu : Discard u) (L : V →L[ℝ] W) :
    Discard (fun k i j => L (u k i j)) := by
  obtain ⟨l,hl,h⟩ := hu
  refine ⟨l,hl,fun i j => ?_⟩
  have ht := (L.continuous.tendsto _).comp (h i j)
  rw [map_zero] at ht
  exact ht.congr fun k => (congrFun (average_map L l (u k i)) j).symm

end UniqueCFT.Rigidity.Ward
end
