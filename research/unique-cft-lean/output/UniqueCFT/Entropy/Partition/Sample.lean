module

public import UniqueCFT.Entropy.Partition.Finite
public import UniqueCFT.Entropy.Strip.Depth
import Mathlib.Tactic.Linarith

/-! Relate the coordinate construction to the common translated and rotated
lattice used by the strip rate. Enlarged pairs are exact translates of the
same two bands. No limiting operation over orientations is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Partition

open Sweep MeasureTheory

/-- Mutual information sampled with a single common grid. -/
def sampleInfo (S : Finset Site → ℝ) (A B : Set ℂ) (ω : Circle × ℂ) : ℝ :=
  cmi S (sites ω A) ∅ (sites ω B)

variable {S : Finset Site → ℝ} {A B : Set ℂ}

theorem sampleInfo_eq (he : S ∅ = 0) (ha : Window A) (hb : Window B) (ω : Circle × ℂ) :
    sampleInfo S A B ω = S (sites ω A) + S (sites ω B) - S (sites ω (A ∪ B)) := by
  simp [sampleInfo, cmi, he, sites_union ha.bounded hb.bounded]

theorem sampleInfo_average (he : S ∅ = 0) (ha : Window A) (hb : Window B) :
    Integrable (sampleInfo S A B) law ∧
    (∫ ω, sampleInfo S A B ω ∂law) = average S A + average S B - average S (A ∪ B) := by
  have h₁ := integrable_sites S ha
  have h₂ := integrable_sites S hb
  have h₃ := integrable_sites S (ha.union hb)
  rw [funext (sampleInfo_eq he ha hb)]
  refine ⟨(h₁.add h₂).sub h₃, ?_⟩
  have h₁₂ : Integrable (fun ω => S (sites ω A) + S (sites ω B)) law := h₁.add h₂
  rw [integral_sub h₁₂ h₃, integral_add h₁ h₂]
  rfl

namespace Layout

variable (p : Layout)

/-- Enlarged block before clipping to a finite volume. -/
def patch (t : ℝ) (i : ℕ) : Set ℂ :=
  {z | p.seam i - p.G / 2 - p.d < z.re ∧
    z.re < p.seam (i + 1) + p.G / 2 + p.d ∧ t - p.d < z.im ∧ z.im < t + p.G + p.d}

theorem window_patch (t : ℝ) (i : ℕ) : Window (p.patch t i) := by
  refine ⟨((isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))).measurableSet,
    (window_strip (max (-(t - p.d)) (t + p.G + p.d))
      (p.seam i - p.G / 2 - p.d) (p.seam (i + 1) + p.G / 2 + p.d)).bounded.subset ?_⟩
  rintro z ⟨ha, hb, hc, hd⟩
  exact ⟨abs_lt.mpr ⟨by linarith [le_max_left (-(t - p.d)) (t + p.G + p.d)],
    hd.trans_le (le_max_right _ _)⟩, ha, hb⟩

/-- A single translation for both members of the enlarged pair. -/
def shift (i : ℕ) : ℂ := ⟨-p.seam i + p.G / 2 + p.d, -p.d⟩

theorem patch_translate (t : ℝ) (i : ℕ) (z : ℂ) :
    z ∈ p.patch t i ↔ p.shift i + z ∈
      band (t - 2 * p.d) (t + p.G) (p.L + p.G + 2 * p.d) := by
  simp only [patch, Set.mem_ofPred_eq, shift, mem_band, Complex.add_im, Complex.add_re, seam_succ]
  constructor <;> rintro ⟨ha, hb, hc, hd⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem integral_patch (he : S ∅ = 0) (hs : TranslationInvariant S) (i : ℕ) :
    (∫ ω, sampleInfo S (p.patch (-p.G) i) (p.patch p.w i) ω ∂law) =
      stripMI S (p.G + 2 * p.d) (p.L + p.G + 2 * p.d) (p.w - 2 * p.d) := by
  have hl (z : ℂ) : z ∈ p.patch (-p.G) i ↔
      p.shift i + z ∈ band (-(p.G + 2 * p.d)) 0 (p.L + p.G + 2 * p.d) := by
    rw [p.patch_translate, neg_add_cancel, neg_add]
    simp [sub_eq_add_neg]
  have hr (z : ℂ) : z ∈ p.patch p.w i ↔ p.shift i + z ∈
      band (p.w - 2 * p.d) (p.w - 2 * p.d + (p.G + 2 * p.d)) (p.L + p.G + 2 * p.d) := by
    rw [p.patch_translate, show p.w - 2 * p.d + (p.G + 2 * p.d) = p.w + p.G by ring]
  rw [(sampleInfo_average he (p.window_patch _ _) (p.window_patch _ _)).2,
    average_translate hs (window_band _ _ _) (p.window_patch _ _) _ hl,
    average_translate hs (window_band _ _ _) (p.window_patch _ _) _ hr,
    average_translate hs ((window_band _ _ _).union (window_band _ _ _))
      ((p.window_patch _ _).union (p.window_patch _ _)) (p.shift i) (fun z => or_congr (hl z) (hr z))]
  rfl

variable {U : Finset Site} {ω : Circle × ℂ}

theorem panel_eq {t : ℝ} (h : sites ω (band t (t + p.G) (p.seam p.n)) ⊆ U) :
    p.panel U (position ω) t = sites ω (band t (t + p.G) (p.seam p.n)) := by
  ext i
  rw [panel, Finset.mem_filter, and_iff_right_of_imp]
  · exact (mem_sites (window_band _ _ _).bounded).symm
  · exact fun hi => h ((mem_sites (window_band _ _ _).bounded).mpr hi)

theorem enlarged_eq {t : ℝ} {i : ℕ} (h : sites ω (p.patch t i) ⊆ U) :
    p.enlarged U (position ω) t i = sites ω (p.patch t i) := by
  ext u
  rw [enlarged, Finset.mem_filter, and_iff_right_of_imp]
  · exact (mem_sites (p.window_patch _ _).bounded).symm
  · exact fun hu => h ((mem_sites (p.window_patch _ _).bounded).mpr hu)

end Layout
end UniqueCFT.Entropy.Partition
end
