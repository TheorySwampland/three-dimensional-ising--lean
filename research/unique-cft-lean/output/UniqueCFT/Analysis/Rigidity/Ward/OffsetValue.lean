module

public import UniqueCFT.Analysis.Rigidity.Ward.Offset
import Mathlib.Tactic.Abel

/-! Two-scale extraction with errors tending to zero for every
fixed pair of offsets. A lattice calculation with these two discarded
terms identifies any finite part of the diagonal sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem average_transpose (A B : List ℝ) (u : ℕ → ℕ → V) (a b : ℕ) :
    average B (fun i => average A (fun j => u j i) a) b =
      average A (fun j => average B (u j) b) a := by
  induction A generalizing u with
  | nil => rfl
  | cons q A ih =>
    let w : ℕ → ℕ → V := fun j => (1-q)⁻¹ • (u (j+1) - q • u j)
    have he : (fun j => average B (w j) b) =
        (1-q)⁻¹ • difference q (fun j => average B (u j) b) := by
      ext j
      simp only [w,map_smul,map_sub,Pi.smul_apply,Pi.sub_apply,difference_apply]
    rw [average_cons,← he]
    exact ih w

theorem offset_value {inner outer : Offset V} {u : ℕ → V} {d : ℕ → ℕ}
    {a b : V} {l : List ℝ} (hin : Discard inner) (hout : Discard outer)
    (hd : Tendsto d atTop atTop) (hl : 1 ∉ l) (hu : Tendsto (average l u) atTop (𝓝 b))
    (ht : ∀ i j, Tendsto (fun k => u (d k+j) + outer k j i + inner k i j) atTop (𝓝 a)) :
    a = b := by
  obtain ⟨A,hA,ha⟩ := hin
  obtain ⟨B,hB,hb⟩ := hout
  have h₁ (i j : ℕ) : Tendsto (fun k => average A u (d k+j) +
      average A (fun t => outer k t i) j) atTop (𝓝 a) := by
    let row (k : ℕ) := (fun t => u (d k+t)) + (fun t => outer k t i) + inner k i
    have he := (average_tendsto (u := row) hA (ht i) j).sub (ha i j)
    rw [sub_zero] at he
    refine he.congr fun k => ?_
    simp only [row,map_add,Pi.add_apply,average_offset,add_sub_cancel_right]
  have h₂ (j : ℕ) : Tendsto (fun k => average A u (d k+j)) atTop (𝓝 a) := by
    let row (k : ℕ) := (fun _ : ℕ => average A u (d k+j)) +
      (fun i => average A (fun t => outer k t i) j)
    have he := (average_tendsto (u := row) hB (fun i => h₁ i j) 0).sub
      (average_tendsto (u := fun k t => average B (outer k t) 0) hA (fun t => hb t 0) j)
    rw [sub_zero] at he
    refine he.congr fun k => ?_
    simp only [row,map_add,Pi.add_apply,average_const hB,average_transpose A B (outer k),
      add_sub_cancel_right]
  have h₃ := average_tendsto (u := fun k j => average A u (d k+j)) hl h₂ 0
  have h₄ := (average_limit hA hu).comp hd
  exact tendsto_nhds_unique h₃ (h₄.congr fun k => by
    rw [average_offset,Nat.add_zero,average_commute]
    rfl)

theorem split_value {inner outer : Offset V} {I O : ℕ → V} {d : ℕ → ℕ}
    {a b : V} {l : List ℝ}
    (hin : Discard (fun k i j => inner k i j - I (d k+j)))
    (hout : Discard (fun k j i => outer k i j - O (d k+j)))
    (hd : Tendsto d atTop atTop) (hl : 1 ∉ l)
    (hu : Tendsto (average l (fun n => O n + I n)) atTop (𝓝 b))
    (ht : ∀ i j, Tendsto (fun k => outer k i j + inner k i j) atTop (𝓝 a)) : a = b := by
  refine offset_value hin hout hd hl hu fun i j => (ht i j).congr fun k => ?_
  abel

end UniqueCFT.Rigidity.Ward
end
