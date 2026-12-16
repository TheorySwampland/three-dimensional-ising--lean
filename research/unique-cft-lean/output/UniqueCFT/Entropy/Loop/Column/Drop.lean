module

public import UniqueCFT.Entropy.Loop.Column.Mutual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! The lower part of the column is charged by the difference of two
ordinary mutual informations. Translating a later slice back into the
present one permits a finite difference of a single monotone function.
No extension to infinite height is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Column

open MeasureTheory Set

variable {a b h K : ℝ} {Z : ℝ → ℝ}

theorem decrease (hab : a ≤ b) (hh : 0 ≤ h) (hz : AntitoneOn Z (Icc a (b+h)))
    (hb : ∀ t ∈ Icc a (b+h), Z t ∈ Icc 0 K) :
    IntervalIntegrable (fun t => Z t - Z (t+h)) volume a b ∧
      (∫ t in a..b, Z t - Z (t+h)) ≤ h*K := by
  have h₁ := le_add_of_nonneg_right (a := a) hh
  have h₂ := le_add_of_nonneg_right (a := b) hh
  have h₃ := add_le_add_left hab h
  have hi {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b+h) :
      IntervalIntegrable Z volume u v := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact hz.mono (Icc_subset_Icc hu hv)
  have hj : IntervalIntegrable (fun t => Z (t+h)) volume a b := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact fun _ hx _ hy he => hz ⟨hx.1.trans (le_add_of_nonneg_right hh),
      add_le_add_left hx.2 h⟩ ⟨hy.1.trans (le_add_of_nonneg_right hh), add_le_add_left hy.2 h⟩
      (add_le_add_left he h)
  have hi₁ := hi le_rfl hab h₂
  have hi₂ := hi le_rfl h₁ h₃
  have hl := intervalIntegral.integral_mono_on h₁ hi₂
    (intervalIntegrable_const (c := K)) (fun x hx => (hb x ⟨hx.1,hx.2.trans h₃⟩).2)
  have hr : 0 ≤ ∫ x in b..b+h, Z x :=
    intervalIntegral.integral_nonneg h₂ fun x hx => (hb x ⟨hab.trans hx.1,hx.2⟩).1
  refine ⟨hi₁.sub hj,?_⟩
  rw [intervalIntegral.integral_sub hi₁ hj, intervalIntegral.integral_comp_add_right]
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hl
  linarith only [hl,hr,intervalIntegral.integral_add_adjacent_intervals hi₁ (hi hab h₂ le_rfl),
    intervalIntegral.integral_add_adjacent_intervals hi₂ (hi h₁ h₃ le_rfl)]

/-- The windows P and V approach each other only by a finite shift of
the radius. P contains the varying upper window D and its moving part U.
The later windows translated by v fit in D and V. -/
structure Pair (a b h : ℝ) (v : ℂ) (U D P V : ℝ → Set ℂ) : Prop where
  order : a ≤ b
  delay : 0 ≤ h
  upper : ∀ r ∈ Icc a (b+h), Window (P r)
  lower : ∀ r ∈ Icc a (b+h), Window (V r)
  apart : ∀ r ∈ Icc a (b+h), Disjoint (P r) (V r)
  top : AntitoneOn P (Icc a (b+h))
  bottom : AntitoneOn V (Icc a (b+h))
  moving : ∀ r ∈ Icc a b, Window (U r)
  outer : ∀ r ∈ Icc a b, Window (D r)
  contains : ∀ r ∈ Icc a b, D r ∪ U r ⊆ P r
  later_top : ∀ r ∈ Icc a b, ∀ z ∈ P (r+h), v + z ∈ D r
  later_bottom : ∀ r ∈ Icc a b, ∀ z ∈ V (r+h), v + z ∈ V r

variable {S : Finset Site → ℝ} {U D P V : ℝ → Set ℂ} {v : ℂ}

def value (S : Finset Site → ℝ) (P V : ℝ → Set ℂ) (r : ℝ) :=
  mutualCost S (P r) (V r)

theorem Pair.antitone (g : Pair a b h v U D P V) (hs : Submodular S) :
    AntitoneOn (value S P V) (Icc a (b+h)) :=
  fun _ hr _ ht he => mutual_mono hs (g.upper _ ht) (g.lower _ ht)
    (g.upper _ hr) (g.lower _ hr) (g.top hr ht he) (g.bottom hr ht he) (g.apart _ hr)

theorem Pair.drop (g : Pair a b h v U D P V) (hs : Submodular S)
    (ht : TranslationInvariant S) {r : ℝ} (hr : r ∈ Icc a b) :
    mutualCost S (D r ∪ U r) (V r) - mutualCost S (D r) (V r) ≤
      value S P V r - value S P V (r+h) := by
  have h₁ : r ∈ Icc a (b+h) := ⟨hr.1,hr.2.trans (le_add_of_nonneg_right g.delay)⟩
  have h₂ : r+h ∈ Icc a (b+h) := ⟨hr.1.trans (le_add_of_nonneg_right g.delay),
    add_le_add_left hr.2 h⟩
  exact sub_le_sub (mutual_mono hs ((g.outer r hr).union (g.moving r hr)) (g.lower _ h₁)
      (g.upper _ h₁) (g.lower _ h₁) (g.contains _ hr) Subset.rfl (g.apart _ h₁))
    (mutual_move hs ht v (g.upper _ h₂) (g.lower _ h₂) (g.outer r hr) (g.lower _ h₁)
      (g.later_top _ hr) (g.later_bottom _ hr)
      ((g.apart _ h₁).mono_left (subset_union_left.trans (g.contains _ hr))))

theorem Pair.estimate (g : Pair a b h v U D P V) (hs : Submodular S)
    (ht : TranslationInvariant S) (hp : ∀ I, 0 ≤ S I)
    (hk : ∀ r ∈ Icc a (b+h), mutualCost S (P r) (V r) ≤ K) :
    ∃ G : ℝ → ℝ, IntervalIntegrable G volume a b ∧
      (∀ r ∈ Icc a b, 0 ≤ G r ∧
        mutualCost S (D r ∪ U r) (V r) - mutualCost S (D r) (V r) ≤ G r) ∧
      (∫ r in a..b, G r) ≤ h*K := by
  have hz := g.antitone hs
  obtain ⟨hi,hl⟩ := decrease g.order g.delay hz (fun r hr =>
    ⟨mutual_nonneg hs hp (g.upper _ hr) (g.lower _ hr),hk r hr⟩)
  refine ⟨_,hi,fun r hr => ⟨sub_nonneg.mpr ?_, g.drop hs ht hr⟩,hl⟩
  exact hz ⟨hr.1,hr.2.trans (le_add_of_nonneg_right g.delay)⟩
    ⟨hr.1.trans (le_add_of_nonneg_right g.delay), add_le_add_left hr.2 h⟩
    (le_add_of_nonneg_right g.delay)

end UniqueCFT.Entropy.Sweep.Column
end
