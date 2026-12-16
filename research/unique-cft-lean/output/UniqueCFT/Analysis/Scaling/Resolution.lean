module

public import UniqueCFT.Analysis.Scaling.Leading
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

/-!
# Resolving the observable expansion on the full space

Peel off the largest real mode. In the remainder the observation has
one fewer rate. All coefficients obtained by this procedure commute
with the original operator and are continuous on the whole space.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Scaling

open Filter Finset
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A R : E →L[ℝ] E} {q : E →L[ℝ] F}
    {s : Finset ℝ} {r : ℝ}

theorem pow_mode {x : E} (hx : A x = r • x) (n : ℕ) :
    (A^n) x = r^n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,hx,smul_smul,pow_succ]

variable [CompleteSpace E]

theorem resolve_aux (hA : IsCompactOperator A)
    (hq : ∀ v : E, q v = 0 → Tendsto (fun n : ℕ => (A^n) v) atTop (𝓝 0))
    (hs : ∀ t ∈ s, 1 ≤ t) (hR : ∀ x, R (A x) = A (R x))
    (h : ∀ x, ∃ c : ℝ → F, Expansion s (fun n => q ((A^n) (R x))) c) :
    ∃ P : ℝ → E →L[ℝ] E,
      (∀ t ∈ s, ∀ x, A (P t x) = t • P t x ∧ P t (A x) = A (P t x)) ∧
      ∀ x, Tendsto (fun n : ℕ => (A^n) (R x - ∑ t ∈ s, P t x)) atTop (𝓝 0) := by
  induction s using Finset.induction_on_max generalizing R with
  | empty =>
    refine ⟨0,by simp,fun x => ?_⟩
    obtain ⟨c,hc⟩ := h x
    simp only [Expansion,sum_empty,sub_zero] at hc ⊢
    exact detect_zero hA hq hc
  | insert r s hlt ih =>
    have hr : r ∉ s := fun h => lt_irrefl _ (hlt _ h)
    have hl : ∀ t ∈ insert r s, t ≤ r := by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact le_rfl
      exact (hlt _ ht).le
    choose c hc using h
    obtain ⟨P,hP⟩ := leading_operator hA hq hs (mem_insert_self r s) hl hR hc
    have hd (x) : (R-P) (A x) = A ((R-P) x) := by
      simp only [sub_apply,hR,(hP x).2.1,map_sub]
    have he (x) : Expansion s (fun n : ℕ => q ((A^n) ((R-P) x))) (c x) := by
      have hu := (hc x).erase (mem_insert_self r s)
      rw [erase_insert hr] at hu
      simpa only [sub_apply,map_sub,pow_mode (hP x).1,map_smul,
        (hP x).2.2] using hu
    obtain ⟨Q,hQ,hU⟩ := ih (fun t ht => hs t (mem_insert_of_mem ht)) hd
      (fun x => ⟨_,he x⟩)
    let M (t : ℝ) := if t = r then P else Q t
    have hM (t) (ht : t ∈ s) : M t = Q t := ite_eq_right (hlt _ ht).ne
    have hm : M r = P := ite_eq_left rfl
    refine ⟨M,?_,fun x => ?_⟩
    · intro t ht x
      rcases mem_insert.mp ht with rfl|ht
      · rw [hm]
        exact ⟨(hP x).1,(hP x).2.1⟩
      rw [hM _ ht]
      exact hQ _ ht x
    · have hu : ∑ t ∈ s, M t x = ∑ t ∈ s, Q t x :=
        sum_congr rfl fun t ht => by rw [hM _ ht]
      rw [sum_insert hr,hm,hu,← sub_sub]
      exact hU x

/-- A full-space expansion by commuting bounded maps. -/
structure Resolution (A : E →L[ℝ] E) (s : Finset ℝ) where
  mode : ℝ → E →L[ℝ] E
  lower : ∀ t ∈ s, 1 ≤ t
  eigen : ∀ t ∈ s, ∀ x, A (mode t x) = t • mode t x
  comm : ∀ t ∈ s, ∀ x, mode t (A x) = A (mode t x)
  decay : ∀ x, Tendsto (fun n : ℕ => (A^n) (x - ∑ t ∈ s, mode t x)) atTop (𝓝 0)

theorem resolve (hA : IsCompactOperator A)
    (hq : ∀ v : E, q v = 0 → Tendsto (fun n : ℕ => (A^n) v) atTop (𝓝 0))
    (hs : ∀ t ∈ s, 1 ≤ t)
    (h : ∀ x, ∃ c : ℝ → F, Expansion s (fun n => q ((A^n) x)) c) :
    Nonempty (Resolution A s) := by
  obtain ⟨P,hP,hU⟩ := resolve_aux (R := 1) hA hq hs (fun _ => rfl) h
  exact ⟨⟨P,hs,fun t ht x => (hP t ht x).1,fun t ht x => (hP t ht x).2,hU⟩⟩

end UniqueCFT.Scaling
end
