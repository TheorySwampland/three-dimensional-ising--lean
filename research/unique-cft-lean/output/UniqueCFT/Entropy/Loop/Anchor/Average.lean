module

public import UniqueCFT.Entropy.Loop.Anchor.Split
public import UniqueCFT.Entropy.TubeExcess
import Mathlib.Tactic.Linarith

/-! Mean increase on the two sides of the swept region. The exterior
does not occur among the sampled sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor

open Set MeasureTheory

def exchange (S : Finset Site → ℝ) (A B D : Set ℂ) :=
  average S (A ∪ B) - average S B + (average S (A ∪ D) - average S D)

variable {S : Finset Site → ℝ} {A B D : Set ℂ}

namespace Layout

variable (g : Layout)

def localCost (g : Layout) (S : Finset Site → ℝ) (ω : Circle × ℂ) :=
  cmi S (sites ω g.right) (sites ω g.disk) (sites ω g.left)

theorem window_sweep (a b : ℝ) : Window (g.sweep a b) := by
  have h := window_tube g.d a b
  refine ⟨h.measurable.preimage (measurable_id.sub measurable_const),?_⟩
  obtain ⟨R,hR⟩ := h.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖g.axis‖,fun z hz => ?_⟩
  exact (norm_le_norm_sub_add z g.axis).trans (add_le_add (hR _ hz) le_rfl)

theorem local_integrable (S : Finset Site → ℝ) : Integrable (g.localCost S) law := by
  have hb : Window g.disk := g.window_sweep _ _
  have ha : Window g.right := (g.window_sweep _ _).sdiff hb
  have hd : Window g.left := (g.window_sweep _ _).sdiff hb
  have h := (((integrable_sites S (ha.union hb)).add
    (integrable_sites S (hb.union hd))).sub (integrable_sites S hb)).sub
      (integrable_sites S ((ha.union hb).union hd))
  simpa only [Pi.add_def, Pi.sub_def, sites_union (ha.union hb).bounded hd.bounded,
    sites_union ha.bounded hb.bounded, sites_union hb.bounded hd.bounded] using! h

theorem local_average (ht : TranslationInvariant S) :
    (∫ ω, g.localCost S ω ∂law) = contact S g.d g.L g.L := by
  have hl := g.long.le
  have hp : g.disk ⊆ g.sweep 0 g.L := fun _ hz => tube_mono le_rfl hl _ hz
  have hq : g.disk ⊆ g.sweep (-g.L) 0 := fun _ hz => tube_mono (neg_nonpos.mpr hl) le_rfl _ hz
  have he (a b : ℝ) : average S (g.sweep a b) = average S (tube g.d a b) :=
    average_translate ht (window_tube _ _ _) (g.window_sweep a b) (-g.axis)
      (fun z => by rw [neg_add_eq_sub]; rfl)
  have hu : g.sweep (-g.L) 0 ∪ g.sweep 0 g.L = g.sweep (-g.L) g.L := by
    ext z
    change z-g.axis ∈ tube g.d (-g.L) 0 ∪ tube g.d 0 g.L ↔ _
    rw [tube_union (neg_nonpos.mpr hl) le_rfl hl]
    rfl
  rw [show g.localCost S = fun ω =>
    cmi S (sites ω g.left) (sites ω g.disk) (sites ω g.right) from funext fun _ => cmi_symm _ _ _ _]
  unfold left right disk contact
  rw [integral_cmi_sdiff S (g.window_sweep _ _) (g.window_sweep _ _) (g.window_sweep _ _) hq hp,
    hu, he, he, he, he,
    integral_cmi_sdiff S (window_tube _ _ _) (window_tube _ _ _) (window_tube _ _ _)
      (tube_mono (neg_nonpos.mpr hl) le_rfl _) (tube_mono le_rfl hl _),
    tube_union (neg_nonpos.mpr hl) le_rfl hl]

end Layout

def frame (S : Finset Site → ℝ) (A B D : Set ℂ) (ω : Circle × ℂ) :=
  Layout.sum S (sites ω A) (sites ω B) (sites ω D)

theorem exchange_integral (S : Finset Site → ℝ) (ha : Window A) (hb : Window B) (hd : Window D) :
    Integrable (frame S A B D) law ∧ (∫ ω, frame S A B D ω ∂law) = exchange S A B D := by
  have h₁ := integrable_sites S (ha.union hb)
  have h₂ := integrable_sites S hb
  have h₃ := integrable_sites S (ha.union hd)
  have h₄ := integrable_sites S hd
  have he : frame S A B D = fun ω =>
      S (sites ω (A ∪ B)) - S (sites ω B) + (S (sites ω (A ∪ D)) - S (sites ω D)) := by
    funext ω
    rw [sites_union ha.bounded hb.bounded, sites_union ha.bounded hd.bounded]
    rfl
  rw [he]
  refine ⟨(h₁.sub h₂).add (h₃.sub h₄),?_⟩
  unfold exchange average
  rw [← integral_sub h₁ h₂,← integral_sub h₃ h₄]
  have hi : Integrable (fun ω => S (sites ω (A ∪ B)) - S (sites ω B)) law := h₁.sub h₂
  have hj : Integrable (fun ω => S (sites ω (A ∪ D)) - S (sites ω D)) law := h₃.sub h₄
  rw [← integral_add hi hj]

end UniqueCFT.Entropy.Sweep.Anchor
end
