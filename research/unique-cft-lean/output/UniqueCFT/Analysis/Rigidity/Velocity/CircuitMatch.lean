module

public import UniqueCFT.Analysis.Rigidity.Velocity.Circuit
public import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Match scalar charges located at an arbitrary finite multiset of
path positions. The two lists use the same ordering, including at ties.
Consequently every path cut is crossed in only one direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

section

variable [LinearOrder ι] {r c : ι → ℝ}

private def start (w : ι → ℝ) (i : ι) := ∑ j ∈ univ.filter (· < i), w j

private def Lower (s : Finset ι) : Prop := ∀ i ∈ s, ∀ j, j < i → j ∈ s

private theorem ordered_sum (w : ι → ℝ) (H : ℝ → ℝ) (s : Finset ι) (hs : Lower s) :
    ∑ i ∈ s, (H (start w i + w i) - H (start w i)) = H (∑ i ∈ s, w i) - H 0 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hx : a ∉ s := fun h => (ha _ h).false
    have h₁ : univ.filter (· < a) = s := by
      ext j
      rw [mem_filter]
      exact ⟨fun hj => (mem_insert.mp (hs a (mem_insert_self _ _) j hj.2)).resolve_left hj.2.ne,
        fun hj => ⟨mem_univ _,ha _ hj⟩⟩
    have h₂ : Lower s := by
      intro i hi j hj
      exact (mem_insert.mp (hs i (mem_insert_of_mem hi) j hj)).resolve_left
        (hj.trans (ha _ hi)).ne
    have he : start w a = ∑ i ∈ s, w i := by rw [start,h₁]
    rw [sum_insert hx,ih h₂,he,sum_insert hx,add_comm (w a)]
    ring

private theorem start_nonneg (hr : ∀ i, 0 ≤ r i) (i : ι) : 0 ≤ start r i :=
  sum_nonneg fun _ _ => hr _

private theorem start_end (hr : ∀ i, 0 ≤ r i) (i : ι) :
    start r i + r i ≤ ∑ j, r j := by
  have hx : i ∉ univ.filter (· < i) := by simp
  rw [start,add_comm,←sum_insert hx]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hr _)

private def joinMass (r c : ι → ℝ) (i j : ι) :=
  (min (start r i+r i) (start c j+c j) - min (start r i) (start c j+c j)) -
    (min (start r i+r i) (start c j) - min (start r i) (start c j))

private theorem join_swap (r c : ι → ℝ) (i j : ι) : joinMass r c i j = joinMass c r j i := by
  rw [joinMass,joinMass,min_comm (start r i+r i) (start c j+c j),
    min_comm (start r i) (start c j+c j),min_comm (start r i+r i) (start c j),
    min_comm (start r i) (start c j)]
  ring

private theorem join_nonneg (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (i j : ι) :
    0 ≤ joinMass r c i j := by
  have ha : start r i ≤ start r i+r i := le_add_of_nonneg_right (hr _)
  have hb : start c j ≤ start c j+c j := le_add_of_nonneg_right (hc _)
  apply sub_nonneg.mpr
  rcases le_total (start r i) (start c j) with h|h
  · rw [min_eq_left h,min_eq_left (h.trans hb)]
    exact sub_le_sub (min_le_min le_rfl hb) le_rfl
  rw [min_eq_right h,min_eq_right (h.trans ha),sub_self]
  exact sub_nonneg.mpr (min_le_min ha le_rfl)

private theorem join_left (hr : ∀ i, 0 ≤ r i) (i : ι) (t : Finset ι) (ht : Lower t) :
    ∑ j ∈ t, joinMass r c i j =
      min (start r i+r i) (∑ j ∈ t, c j) - min (start r i) (∑ j ∈ t, c j) := by
  have ha := start_nonneg hr i
  have hb := add_nonneg ha (hr i)
  have he := ordered_sum c (fun x => min (start r i+r i) x - min (start r i) x) t ht
  simpa only [joinMass,min_eq_right hb,min_eq_right ha,sub_self,sub_zero] using he

private theorem join_row (hr : ∀ i, 0 ≤ r i) (h : ∑ j, r j = ∑ j, c j) (i : ι) :
    ∑ j, joinMass r c i j = r i := by
  have he := start_end hr i
  have ha := (le_add_of_nonneg_right (hr i)).trans he
  rw [join_left hr i univ (fun _ _ _ _ => mem_univ _),←h,min_eq_left he,
    min_eq_left ha,add_sub_cancel_left]

private theorem join_square (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i)
    (s : Finset ι) (hs : Lower s) :
    ∑ i ∈ s, ∑ j ∈ s, joinMass r c i j = min (∑ i ∈ s, r i) (∑ j ∈ s, c j) := by
  simp only [join_left hr _ s hs]
  have he : 0 ≤ ∑ j ∈ s, c j := sum_nonneg fun _ _ => hc _
  rw [ordered_sum r (fun x => min x (∑ j ∈ s, c j)) s hs,min_eq_left he,sub_zero]

private theorem join_cross (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i)
    (h : ∑ i, r i = ∑ i, c i) (s : Finset ι) (hs : Lower s) :
    ∑ i ∈ s, ∑ j ∈ sᶜ, joinMass r c i j =
      (∑ i ∈ s, r i) - min (∑ i ∈ s, r i) (∑ j ∈ s, c j) := by
  rw [← join_square hr hc s hs,eq_sub_iff_add_eq,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm,sum_add_sum_compl,join_row hr h]

private theorem both (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i)
    (h : ∑ i, r i = ∑ i, c i) (s : Finset ι) (hs : Lower s) :
    (∑ i ∈ s, ∑ j ∈ sᶜ, joinMass r c i j) + (∑ i ∈ sᶜ, ∑ j ∈ s, joinMass r c i j) =
      |(∑ i ∈ s, r i) - ∑ i ∈ s, c i| := by
  have hr' := join_cross hc hr h.symm s hs
  simp_rw [join_swap c r] at hr'
  rw [sum_comm] at hr'
  rw [join_cross hr hc h s hs,hr',min_comm (∑ i ∈ s, c i)]
  rcases le_total (∑ i ∈ s, r i) (∑ i ∈ s, c i) with ht|ht
  · rw [min_eq_left ht,abs_of_nonpos (sub_nonpos.mpr ht)]
    ring
  rw [min_eq_right ht,abs_of_nonneg (sub_nonneg.mpr ht)]
  ring

end

theorem matching (z : ι → ℕ) {f : ι → ℝ} (h : (∑ i, f i) = 0) :
    ∃ M : ι → ι → ℝ, (∀ i j, 0 ≤ M i j) ∧ (∀ i, (∑ j, M i j) = (f i)⁺) ∧
      (∀ j, (∑ i, M i j) = (-f j)⁺) ∧ ∀ k : ℕ,
      (∑ i, ∑ j, if (z i ≤ k ∧ k < z j) ∨ (z j ≤ k ∧ k < z i) then M i j else 0) =
        |∑ i, if z i ≤ k then f i else 0| := by
  let rank (i : ι) := toLex (z i,Fintype.equivFin ι i)
  have hinj : Function.Injective rank := by
    intro i j hij
    exact (Fintype.equivFin ι).injective (congrArg (fun p => (ofLex p).2) hij)
  let _ : LinearOrder ι := LinearOrder.lift' rank hinj
  have hm : Monotone z := fun _ _ h => Prod.Lex.monotone_fst_ofLex (show rank _ ≤ rank _ from h)
  let r := fun i => (f i)⁺
  let c := fun i => (-f i)⁺
  have hr (i) : 0 ≤ r i := posPart_nonneg _
  have hc (i) : 0 ≤ c i := posPart_nonneg _
  have hv (s : Finset ι) : (∑ i ∈ s, r i) - ∑ i ∈ s, c i = ∑ i ∈ s, f i := by
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun i _ => posPart_sub_negPart _
  have he := sub_eq_zero.mp ((hv univ).trans h)
  refine ⟨joinMass r c,join_nonneg hr hc,join_row hr he,?_,?_⟩
  · intro j
    simp_rw [join_swap r c]
    exact join_row hc he.symm j
  intro k
  let s := univ.filter (fun i => z i ≤ k)
  have hs : Lower s := fun i hi j hj =>
    mem_filter.mpr ⟨mem_univ j,(hm hj.le).trans (mem_filter.mp hi).2⟩
  have ht : sᶜ = univ.filter (fun i => k < z i) := by
    ext i
    simp [s]
  rw [←sum_filter,←hv s,←both hr hc he s hs,←sum_add_sum_compl s]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
  · have hx := (mem_filter.mp hi).2
    rw [ht,sum_filter]
    simp only [hx,true_and,not_lt.mpr hx,and_false,or_false]
  have hx : k < z i := (mem_filter.mp (ht ▸ hi : i ∈ univ.filter (fun i => k < z i))).2
  simp only [s,sum_filter,hx,not_le.mpr hx,false_and,and_true,false_or]

end UniqueCFT.Rigidity.Velocity.Circuit
end
