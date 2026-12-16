module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Compress the complement of finitely many short intervals by
successively clipping the unrecorded part of each displacement.
The result preserves every chosen displacement with its sign. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

private def clip (a b x : ℝ) : ℝ := max (min a b) (min (max a b) x)

private theorem clip_values (a b : ℝ) : clip a b a = a ∧ clip a b b = b := by
  unfold clip
  rw [min_eq_right (le_max_left _ _),min_eq_right (le_max_right _ _),
    max_eq_right (min_le_left _ _),max_eq_right (min_le_right _ _)]
  exact ⟨rfl,rfl⟩

private theorem clip_incr {x y : ℝ} (a b : ℝ) (h : x ≤ y) :
    0 ≤ clip a b y - clip a b x ∧ clip a b y - clip a b x ≤ y-x := by
  refine ⟨sub_nonneg.mpr (max_le_max le_rfl (min_le_min le_rfl h)),?_⟩
  let l := min a b
  let u := max a b
  change max l (min u y) - max l (min u x) ≤ y-x
  rw [sub_le_iff_le_add]
  have h₁ : l ≤ max l (min u x) := le_max_left _ _
  have h₂ : min u x ≤ max l (min u x) := le_max_right _ _
  refine max_le (by linarith only [h,h₁]) ?_
  rcases le_total u x with hu|hu
  · rw [min_eq_left hu] at h₂ ⊢
    exact (min_le_left _ _).trans (by linarith only [h,h₂])
  rw [min_eq_right hu] at h₂ ⊢
  exact (min_le_right _ _).trans (by linarith only [h₂])

private theorem clip_gap (a b x y : ℝ) : clip a b y-clip a b x ≤ |b-a| := by
  have h₁ : clip a b y ≤ max a b :=
    max_le ((min_le_left _ _).trans (le_max_left _ _)) (min_le_left _ _)
  have h₂ : min a b ≤ clip a b x := le_max_left _ _
  apply (sub_le_sub h₁ h₂).trans
  rcases le_total a b with h|h
  · rw [max_eq_right h,min_eq_left h]
    exact le_abs_self _
  rw [max_eq_left h,min_eq_right h,abs_sub_comm]
  exact le_abs_self _

private theorem increment_abs {φ : ℝ → ℝ}
    (h : ∀ x y, x ≤ y → 0 ≤ φ y-φ x ∧ φ y-φ x ≤ y-x)
    (x y : ℝ) : |(y-φ y)-(x-φ x)| ≤ |y-x| := by
  rcases le_total x y with he|he
  · exact abs_le.mpr (by
      rw [abs_of_nonneg (sub_nonneg.mpr he)]
      constructor <;> linarith only [he,(h x y he).1,(h x y he).2])
  rw [abs_sub_comm,abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr he)]
  rw [abs_le]
  constructor <;> linarith only [he,(h y x he).1,(h y x he).2]

private theorem record {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {t : ℝ}
    (h : ∀ i ∈ s, |b i-a i| ≤ t) :
    ∃ φ : ℝ → ℝ, (∀ x y, x ≤ y → 0 ≤ φ y-φ x ∧ φ y-φ x ≤ y-x) ∧
      (∀ i ∈ s, φ (b i)-φ (a i) = b i-a i) ∧ ∀ x y, φ y-φ x ≤ (s.card:ℝ)*t := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,fun x y h => ?_,by simp,by simp⟩
    exact ⟨by simp,by simpa using sub_nonneg.mpr h⟩
  | @insert i s hi ih =>
    obtain ⟨φ,hφ,he,hb⟩ := ih fun j hj => h _ (mem_insert_of_mem hj)
    let g (x : ℝ) := x-φ x
    let c := clip (g (a i)) (g (b i))
    refine ⟨fun x => φ x+c (g x),?_,?_,?_⟩
    · intro x y hxy
      obtain ⟨h₁,h₂⟩ := hφ x y hxy
      have hg : g x ≤ g y := by unfold g; linarith only [h₂]
      have hc : 0 ≤ c (g y)-c (g x) ∧ c (g y)-c (g x) ≤ g y-g x := clip_incr _ _ hg
      have hh : g y-g x = y-x-(φ y-φ x) := by unfold g; abel
      constructor <;> linarith only [h₁,h₂,hc.1,hc.2,hh]
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · obtain ⟨hu,hv⟩ := clip_values (g (a j)) (g (b j))
        change φ (b j)+clip _ _ (g (b j))-(φ (a j)+clip _ _ (g (a j))) = _
        rw [hu,hv]
        unfold g
        abel
      have hg : g (b j) = g (a j) := by unfold g; linarith only [he j hj]
      change φ (b j)+c (g (b j))-(φ (a j)+c (g (a j))) = _
      rw [hg,add_sub_add_right_eq_sub,he j hj]
    intro x y
    have hgap : c (g y)-c (g x) ≤ t := (clip_gap _ _ _ _).trans
      ((increment_abs hφ (a i) (b i)).trans (h i (mem_insert_self _ _)))
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [hgap,hb x y]

theorem truncate {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {t : ℝ}
    (_ht : 0 ≤ t) (h : ∀ i ∈ s, |b i-a i| ≤ t) :
    ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ i ∈ s, φ (b i)-φ (a i) = b i-a i) ∧
      ∀ x y, |φ y-φ x| ≤ (s.card:ℝ)*t := by
  obtain ⟨φ,hφ,he,hb⟩ := record s a b h
  refine ⟨φ,fun x y h => sub_nonneg.mp (hφ x y h).1,he,fun x y => abs_le.mpr ?_⟩
  exact ⟨by linarith only [hb y x],hb x y⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end
