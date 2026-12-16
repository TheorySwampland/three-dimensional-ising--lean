module

public import UniqueCFT.Lattice.Loop.Anchor.Fee
public import UniqueCFT.Entropy.Loop.Anchor.Average
import Mathlib.Tactic.Linarith

/-! Passing the two anchored inequalities to the infinite lattice.
At each fixed frame only finite sets of sites enter the limiting
entropy differences. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Layout

open Inner.Polygon.Rectangle Filter Set MeasureTheory QFTModel.Ising3D
open scoped Topology

variable (ν : CriticalState) {A B D : Set ℂ} {C d₀ : ℝ}

theorem frame_tendsto (ha : Window A) (hb : Window B) (hd : Window D) (ω : Circle × ℂ) :
    Tendsto (fun n => sum (profile n ∅)
      (clip (planeBox n) (position ω) A) (clip (planeBox n) (position ω) B)
      (clip (planeBox n) (position ω) D)) atTop
      (𝓝 (frame (planeEntropy ν) A B D ω)) := by
  have h := tendsto_planeBoxEntropy ν
  apply (((h (sites ω A ∪ sites ω B)).sub (h (sites ω B))).add
    ((h (sites ω A ∪ sites ω D)).sub (h (sites ω D)))).congr'
  filter_upwards [clip_eventually ha.bounded ω,clip_eventually hb.bounded ω,
    clip_eventually hd.bounded ω] with n hx hy hz
  rw [← hx,← hy,← hz,sum]
  have hu := sub (planeBox n) (position ω)
  unfold profile
  rw [Pinned.profile_unpinned _ (Finset.union_subset (hu A) (hu B)),Pinned.profile_unpinned _ (hu B),
    Pinned.profile_unpinned _ (Finset.union_subset (hu A) (hu D)),Pinned.profile_unpinned _ (hu D)]

variable (g : Layout)

theorem arm_limit (ω : Circle × ℂ) :
    Tendsto (fun n => g.arm (planeBox n) (position ω) (profile n ∅)) atTop
      (𝓝 (g.localCost (planeEntropy ν) ω)) :=
  frame_limit ν ((g.window_sweep _ _).sdiff (g.window_sweep _ _)) (g.window_sweep _ _)
    ((g.window_sweep _ _).sdiff (g.window_sweep _ _)) ω

theorem window_flip {A : Set ℂ} (ha : Window A) : Window (g.flip A) := by
  have he : g.rev = fun z => g.shift - z := rfl
  rw [flip,he]
  refine ⟨ha.measurable.preimage (measurable_const.sub measurable_id),?_⟩
  obtain ⟨R,hR⟩ := ha.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨‖g.shift‖ + R,fun z hz => ?_⟩
  have ht := norm_sub_le g.shift (g.shift-z)
  rw [sub_sub_cancel] at ht
  exact ht.trans (add_le_add le_rfl (hR _ hz))

theorem sites_rev (ha : Window A) (ω : Circle × ℂ) :
    sites (g.reversed ω) A = sites ω (g.flip A) := by
  ext i
  rw [mem_sites ha.bounded,mem_sites (g.window_flip ha).bounded,position_rev]
  rfl

theorem rev_average {S : Finset Site → ℝ} (ht : TranslationInvariant S) (ha : Window A) :
    average S (g.flip A) = average S A :=
  average_rigid ht ha (g.window_flip ha) g.shift (-1) (fun z => by rw [← g.rev_eq]; rfl)

theorem arm_reversed {S : Finset Site → ℝ} (ht : TranslationInvariant S) :
    Integrable (fun ω => g.localCost S (g.reversed ω)) law ∧
    (∫ ω, g.localCost S (g.reversed ω) ∂law) = contact S g.d g.L g.L := by
  have ha : Window g.disk := g.window_sweep _ _
  have hb : Window g.left := (g.window_sweep _ _).sdiff ha
  have hd : Window g.right := (g.window_sweep _ _).sdiff ha
  have hi : Integrable (fun ω => g.localCost S (g.reversed ω)) law := by
    have h₁ := g.window_flip ha
    have h₂ := g.window_flip hb
    have h₃ := g.window_flip hd
    have h := (((integrable_sites S (h₃.union h₁)).add
      (integrable_sites S (h₁.union h₂))).sub (integrable_sites S h₁)).sub
        (integrable_sites S ((h₃.union h₁).union h₂))
    simp only [localCost,g.sites_rev ha,g.sites_rev hb,g.sites_rev hd]
    simpa only [Pi.add_def, Pi.sub_def, sites_union (h₃.union h₁).bounded h₂.bounded,
      sites_union h₃.bounded h₁.bounded,sites_union h₁.bounded h₂.bounded] using! h
  refine ⟨hi,?_⟩
  have hl := g.long.le
  have hp : g.disk ⊆ g.sweep 0 g.L := fun _ hz => tube_mono le_rfl hl _ hz
  have hq : g.disk ⊆ g.sweep (-g.L) 0 := fun _ hz => tube_mono (neg_nonpos.mpr hl) le_rfl _ hz
  have hz (A B : Set ℂ) : g.flip (A \ B) = g.flip A \ g.flip B := rfl
  have hw := g.window_sweep
  rw [← g.local_average ht]
  simp only [localCost,g.sites_rev ha,g.sites_rev hb,g.sites_rev hd]
  simp only [left,right,hz]
  rw [integral_cmi_sdiff S (g.window_flip (hw _ _)) (g.window_flip ha)
    (g.window_flip (hw _ _)) (preimage_mono hp) (preimage_mono hq),
    integral_cmi_sdiff S (hw _ _) ha (hw _ _) hp hq]
  rw [show g.flip (g.sweep 0 g.L) ∪ g.flip (g.sweep (-g.L) 0) =
    g.flip (g.sweep 0 g.L ∪ g.sweep (-g.L) 0) from rfl, g.rev_average ht (hw _ _),
    g.rev_average ht (hw _ _), g.rev_average ht ha, g.rev_average ht ((hw _ _).union (hw _ _))]

variable {g}

theorem Junction.large (p : g.Junction A B D)
    (ha : Window A) (hb : Window B) (hd : Window D)
    (h : PlaneRectangleDomination C d₀) (hC : 0 ≤ C) (hδ : d₀ ≤ g.δ) :
    exchange (planeEntropy ν) A B D ≤ 2*excess (planeEntropy ν) g.d g.L + 8*g.price C := by
  have ht := planeEntropy_translation ν
  obtain ⟨hi,he⟩ := exchange_integral (planeEntropy ν) ha hb hd
  obtain ⟨hj,hj'⟩ := g.arm_reversed ht
  have hk := g.local_integrable (planeEntropy ν)
  have hm : Integrable (fun ω => g.localCost (planeEntropy ν) ω +
      g.localCost (planeEntropy ν) (g.reversed ω)) law := hk.add hj
  have hu := integral_mono hi (hm.add (integrable_const (8*g.price C))) (fun ω =>
    le_of_tendsto_of_tendsto (frame_tendsto ν ha hb hd ω)
      (((arm_limit ν g ω).add (arm_limit ν g (g.reversed ω))).add_const _)
      (p.box_bound h hC hδ ω))
  simp only [Pi.add_apply] at hu
  rw [he,integral_add hm (integrable_const _),integral_add hk hj,hj',g.local_average ht,
    integral_const,probReal_univ,one_smul] at hu
  linarith only [hu,contact_le_excess (planeEntropy_submodular ν) ht
    (planeEntropy_nonneg ν) g.d g.long.le g.long.le]

end UniqueCFT.Entropy.Sweep.Anchor.Layout
end
