module

public import UniqueCFT.Lattice.Loop.ContactPrice
public import UniqueCFT.Lattice.Inner.Saturation.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two fixed terminal radii suffice for every pair of physical labels.
First intersect the nine angular margin conditions, then choose each
radius in a nonempty interval meeting the common set of good radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Curve Set MeasureTheory Real Filter Inner.Saturation
open QFTModel.Ising3D (CriticalState)
open scoped Topology

def PairBridge (allowed : ℝ → Prop) (w : ℝ) (A B : Set ℂ) : Prop :=
  Bridge allowed w ∅ (A ∩ B) (A \ B) (B \ A)

structure ContactBridges (allowed : ℝ → Prop) (w d r : ℝ) : Prop where
  gap : PairBridge allowed w (long₁ d r) (long₂ d r)
  step : ∀ j ∈ Finset.Ico 4 12, PairBridge allowed w (stepFirst d r j) (stepSecond d r j)

def FlankMargin (m ρ : ℝ) : Prop :=
  ∀ ⦃d r : ℝ⦄ ⦃A B : Set ℂ⦄, ContactRange d r → Flanks d r m A B →
    (∀ z ∈ closure (A \ B), 2*ρ ≤ side m z) ∧
    (∀ z ∈ closure (B \ A), side m z ≤ -(2*ρ))

theorem small_flank (m : ℝ) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), FlankMargin m ρ := by
  obtain ⟨c,hc,h⟩ := flanks_margin m
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hc))] with ρ hρ
  have he : 2*ρ ≤ c := by linarith
  intro d r A B hr hf
  obtain ⟨hl,hu⟩ := h hr hf
  exact ⟨fun z hz => he.trans (hl z hz),fun z hz => (hu z hz).trans (neg_le_neg he)⟩

private theorem select_radius {good p : ℝ → Prop}
    (hg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), good x)
    (hp : ∀ᶠ x in 𝓝[>] (0 : ℝ), p x) :
    ∃ x : ℝ, 0 < x ∧ good x ∧ p x := by
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  have hn : (volume : Measure ℝ) (Ioo 0 b) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hb)).ne'
  have : NeZero ((volume : Measure ℝ).restrict (Ioo 0 b)) :=
    ⟨mt Measure.restrict_eq_zero.mp hn⟩
  obtain ⟨x,hx,hg'⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset (show Ioo 0 b ⊆ Ioi 0 from Ioo_subset_Ioi_self) hg)).exists
  exact ⟨x,hx.1,hg',h hx⟩

theorem TrackBridges.uniform (ht : TrackBridges) {good : ℝ → Prop}
    (hg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), good x) :
    ∃ ρ ρ₂ : ℝ, good ρ ∧ good ρ₂ ∧ ∀ ⦃d r : ℝ⦄, ContactRange d r →
      ContactBridges (fun x => x = ρ ∨ x = ρ₂) (gatePrice ρ ρ₂) d r := by
  have hsmall {b : ℝ} (hb : 0 < b) : ∀ᶠ x in 𝓝[>] (0 : ℝ), 200*x ≤ b := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show 0 < b/200 from by positivity))] with x hx
    linarith
  obtain ⟨ρ,hρ,hg₁,hs,hl,hu⟩ := select_radius hg ((hsmall lineWidth_pos).and
    ((small_flank gapAngle).and ((eventually_all_finset (Finset.Ico (4:ℕ) 12)).mpr
      fun j _ => small_flank (stepAngle j))))
  obtain ⟨ρ₂,hρ₂,hg₂,hs₂⟩ := select_radius hg (hsmall hρ)
  refine ⟨ρ,ρ₂,hg₁,hg₂,fun d r h => ?_⟩
  have h₁ := hl h h.toGap.gap_flanks
  refine ⟨ht h h.toGap.gap_flanks h.toGap.gap_track Subset.rfl Subset.rfl h₁.1 h₁.2
    hρ hs hρ₂ hs₂ (.inl rfl) (.inr rfl),fun j hj => ?_⟩
  have h₂ := hu j hj h (step_flanks d r hj)
  exact ht h (step_flanks d r hj) (h.toGap.step_track hj) Subset.rfl Subset.rfl
    h₂.1 h₂.2 hρ hs hρ₂ hs₂ (.inl rfl) (.inr rfl)

theorem terminal_limit {ν : CriticalState} {t : ℕ → ℝ} {q : ℝ → ℝ → ℝ} {ρ : ℝ}
    (h : AtRadius ν t q ρ) :
    Tendsto (fun j => contact (planeEntropy ν) (exp (t j)*ρ)
      (exp (t j)*(3*ρ)) (exp (t j)*(3*ρ))) atTop (𝓝 (q 3 3)) := by
  apply (h.contact 3 3 (by norm_num) (by norm_num)).congr
  intro j
  rw [mul_left_comm (3:ℝ)]

end UniqueCFT.Entropy.Sweep.ArcLoop
end
