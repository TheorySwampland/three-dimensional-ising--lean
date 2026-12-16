module

public import UniqueCFT.Entropy.Inner.Rectangle.Region
import Mathlib.Tactic.Linarith

/-! A stepped central opening. The tall middle step protects the full
disks. The shorter shoulders leave an interval of empty space at the
inner ends of the two horizontal cuts. No curved interpolation is
needed for the rectangle comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open Set

def axis (i : Bool) (x : ℝ) : ℝ := if i then x else -x

theorem axis_neg (i : Bool) (x : ℝ) : axis (!i) x = -axis i x := by cases i <;> simp [axis]

theorem axis_abs (i : Bool) (x : ℝ) : |axis i x| = |x| := by cases i <;> simp [axis]

theorem axis_le (i : Bool) (x : ℝ) : axis i x ≤ |x| :=
  (le_abs_self _).trans_eq (axis_abs _ _)

theorem axis_pos {i : Bool} {x : ℝ} (hx : 0 < axis i x) : axis i x = |x| :=
  (abs_of_pos hx).symm.trans (axis_abs _ _)

theorem axis_choice (x : ℝ) : axis true x = |x| ∨ axis false x = |x| := by
  rcases le_total 0 x with h|h
  · exact Or.inl (abs_of_nonneg h).symm
  · exact Or.inr (abs_of_nonpos h).symm

def outer (s : ℝ) : Set ℂ := {z | |z.re| < 5000*s ∧ |z.im| < 1000*s}

def hole (s : ℝ) : Set ℂ :=
  {z | |z.re| ≤ 30*s ∧ |z.im| ≤ 986*s ∧ (|z.re| ≤ 10*s → |z.im| ≤ 980*s)}

def joint (s : ℝ) := disk s true ∪ disk s false

def wing (s : ℝ) (i : Bool) : Set ℂ :=
  {z | z ∈ outer s ∧ z ∉ hole s ∧ z ∉ joint s ∧ 0 < axis i z.re}

def keep (s : ℝ) (i : Bool) : Set ℂ :=
  {z | z ∈ wing s i ∧ (axis i z.re ≤ 10*s ∨ 982*s ≤ |z.im|)}

def band (s : ℝ) (i j : Bool) : Set ℂ :=
  {z | z ∈ wing s i ∧ 30*s ≤ axis i z.re ∧ 982*s ≤ axis j z.im ∧ axis j z.im ≤ 984*s}

def guard (s : ℝ) (i : Bool) : Set ℂ :=
  {z | z ∉ wing s i ∧ 29*s ≤ axis i z.re ∧ axis i z.re ≤ 5001*s ∧
    981*s ≤ |z.im| ∧ |z.im| ≤ 985*s}

def endWing (s : ℝ) (i j : Bool) : Set ℂ :=
  {z | z ∈ keep s i ∪ guard s i ∧ 0 < axis j z.im}

variable {s : ℝ} {i j : Bool} {z : ℂ}

theorem mem_middle : z ∈ middle s ↔ |z.im| < 1000*s ∧ |z.re| < 500*s := by
  rw [middle,mem_strip,abs_lt (a := z.re)]

theorem hole_middle (hs : 0 < s) : hole s ⊆ middle s := by
  intro z hz
  rw [mem_middle]
  exact ⟨by linarith only [hs,hz.2.1],by linarith only [hs,hz.1]⟩

theorem middle_outer (hs : 0 < s) : middle s ⊆ outer s := by
  intro z hz
  rw [mem_middle] at hz
  exact ⟨by linarith only [hs,hz.2],hz.1⟩

theorem panel_outer (hs : 0 < s) (i : Bool) : panel s i ⊆ outer s := by
  intro z hz
  refine ⟨abs_lt.mpr ?_,?_⟩
  · cases i <;> simp only [panel, Bool.false_eq_true, ↓reduceIte, mem_strip] at hz <;>
      constructor <;> linarith only [hs,hz.2.1,hz.2.2]
  · cases i <;> exact hz.1

theorem panel_side (h : z ∈ panel s i \ middle s) : 500*s ≤ axis i z.re := by
  have hn := h.2
  have hp := h.1
  cases i <;> simp only [panel,middle,axis,Bool.false_eq_true,↓reduceIte,mem_strip] at hp hn ⊢
  · by_contra! ha
    exact hn ⟨hp.1,by linarith,hp.2.2⟩
  · exact le_of_not_gt fun ha => hn ⟨hp.1,hp.2.1,ha⟩

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
