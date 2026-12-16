module

public import UniqueCFT.Entropy.Inner.Far.Branch
public import UniqueCFT.Entropy.Inner.Crown.Average
public import UniqueCFT.Entropy.Loop.Column.Mutual
import Mathlib.Tactic.Linarith

/-! The order of the two arms depends on the anchor. Conditional
information is symmetric in the arms and translation of all three
windows disappears on taking the frame average. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set MeasureTheory UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

variable (g : Column) (r : ℝ) (i j : Bool)

def reading {ι : Type*} [DecidableEq ι] (U : Finset ι) (p : ι → ℂ) (S : Finset ι → ℝ) :=
  cmi S (clip U p (g.branch r true i j)) (clip U p (g.disk r i j)) (clip U p (g.branch r false i j))

def sample (S : Finset Site → ℝ) (ω : Circle × ℂ) :=
  cmi S (sites ω (g.branch r true i j)) (sites ω (g.disk r i j)) (sites ω (g.branch r false i j))

theorem window_sweep (a b : ℝ) : Window (g.sweep r i j a b) := by
  simpa only [sweep,Set.preimage,neg_add_eq_sub] using
    Sweep.Column.window_preimage_add (-(g.center r i j)) (window_tube (g.rad j) a b)

theorem window_disk : Window (g.disk r i j) := window_ball _ _

theorem window_branch (a : Bool) : Window (g.branch r a i j) := by
  rw [branch]
  split <;> exact (g.window_sweep _ _ _ _ _).sdiff (g.window_disk _ _ _)

theorem sample_integrable (S : Finset Site → ℝ) : Integrable (g.sample r i j S) law :=
  Geometry.Crown.Layout.integrable_cmi S (g.window_branch r i j true) (g.window_disk r i j)
    (g.window_branch r i j false)

variable {S : Finset Site → ℝ}

theorem sample_mean (ht : TranslationInvariant S) :
    (∫ ω, g.sample r i j S ω ∂law) = contact S (g.rad j) (2*g.rad j) (2*g.rad j) := by
  have he (ω : Circle × ℂ) : g.sample r i j S ω =
      cmi S (sites ω (g.negative r i j)) (sites ω (g.disk r i j)) (sites ω (g.positive r i j)) := by
    cases i
    · rfl
    · exact cmi_symm _ _ _ _
  have hu : tube (g.rad j) 0 0 ⊆ tube (g.rad j) (-(2*g.rad j)) 0 ∧
      tube (g.rad j) 0 0 ⊆ tube (g.rad j) 0 (2*g.rad j) := by
    rcases le_or_gt 0 (g.rad j) with h|h
    · exact ⟨tube_mono (neg_nonpos.mpr (mul_nonneg zero_le_two h)) le_rfl _,
        tube_mono le_rfl (mul_nonneg zero_le_two h) _⟩
    · have h₀ : tube (g.rad j) 0 0 ⊆ (∅ : Set ℂ) :=
        fun z hz => (h.not_ge ((abs_nonneg z.im).trans hz.1.le)).elim
      exact ⟨h₀.trans (empty_subset _),h₀.trans (empty_subset _)⟩
  have hm (a b : ℝ) : average S (g.sweep r i j a b) = average S (tube (g.rad j) a b) :=
    average_translate ht (window_tube _ _ _) (g.window_sweep _ _ _ _ _) (-(g.center r i j))
      (fun _ => by rw [neg_add_eq_sub]; rfl)
  simp_rw [he,negative,positive,← g.sweep_zero]
  rw [integral_cmi_sdiff S (g.window_sweep _ _ _ _ _) (g.window_sweep _ _ _ _ _)
    (g.window_sweep _ _ _ _ _) (fun _ hz => hu.1 hz) (fun _ hz => hu.2 hz),
    contact,integral_cmi_sdiff S (window_tube _ _ _) (window_tube _ _ _)
      (window_tube _ _ _) hu.1 hu.2,hm,hm,hm]
  congr 1
  exact average_translate ht ((window_tube _ _ _).union (window_tube _ _ _))
    ((g.window_sweep _ _ _ _ _).union (g.window_sweep _ _ _ _ _))
    (-(g.center r i j)) (fun _ => by rw [neg_add_eq_sub]; rfl)

end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
