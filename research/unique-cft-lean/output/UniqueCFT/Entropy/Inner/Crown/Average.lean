module

public import UniqueCFT.Entropy.Inner.Crown.Cut
public import UniqueCFT.Entropy.Inner.Crown.Arm
public import UniqueCFT.Entropy.TubeExcess
import Mathlib.Tactic.Linarith

/-! Extend the two local observations to full arms and average their
conditional information in the same rigid frame as the first entries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Entropy Entropy.Partition Entropy.Sweep Entropy.Sweep.Inner.Polygon.Rectangle
open MeasureTheory Set

variable {g : Layout} {A B D : Set ℂ} {e : ℝ}

def diskReading (g : Layout) {ι : Type*} [DecidableEq ι] (U : Finset ι) (p : ι → ℂ)
    (S : Finset ι → ℝ) (j : Bool) :=
  cmi S (clip U p (g.left j)) (clip U p (g.disk j)) (clip U p (g.right j))

theorem extend {ι : Type*} [DecidableEq ι] {U : Finset ι} {p : ι → ℂ}
    {S : Finset ι → ℝ} (hs : Submodular S) (j : Bool) :
    g.endGap U p S j ≤ g.diskReading U p S j := by
  have h := hs.cmi_mono (B := clip U p (g.disk j)) (mono U p (g.end_left j))
    (mono U p (g.end_right j)) (disjoint _ _ (g.arms_disjoint j))
  cases j
  · rw [endGap,cmi_symm]
    exact h
  · exact h

theorem Split.arm_bound {ι : Type*} [DecidableEq ι] {U : Finset ι}
    {S : Finset ι → Finset ι → ℝ} {p : ι → ℂ}
    (h : g.Split A B D) (hl : Law U S) (hc : g.Fees U S p e) :
    cmi (S ∅) (clip U p A) (clip U p B) (clip U p D) ≤
      14*e + g.diskReading U p (S ∅) true + g.diskReading U p (S ∅) false := by
  have hs := hl.submodular ∅ (Finset.empty_subset _)
  exact (h.finite hl hc).trans
    (add_le_add (add_le_add le_rfl (extend hs true)) (extend hs false))

def sample (g : Layout) (S : Finset Site → ℝ) (j : Bool) (ω : Circle × ℂ) :=
  cmi S (sites ω (g.left j)) (sites ω (g.disk j)) (sites ω (g.right j))

variable {S : Finset Site → ℝ}

theorem integrable_cmi (S : Finset Site → ℝ) (ha : Window A) (hb : Window B)
    (hd : Window D) :
    Integrable (fun ω => cmi S (sites ω A) (sites ω B) (sites ω D)) law := by
  have h := (((integrable_sites S (ha.union hb)).add
    (integrable_sites S (hb.union hd))).sub (integrable_sites S hb)).sub
      (integrable_sites S ((ha.union hb).union hd))
  simpa only [Pi.add_def,Pi.sub_def,sites_union (ha.union hb).bounded hd.bounded,
    sites_union ha.bounded hb.bounded,sites_union hb.bounded hd.bounded] using! h

theorem sample_integrable (g : Layout) (S : Finset Site → ℝ) (j : Bool) :
    Integrable (g.sample S j) law :=
  integrable_cmi S (g.window_left j) (g.window_disk j) (g.window_right j)

theorem sample_mean (g : Layout) (ht : TranslationInvariant S) (j : Bool) :
    (∫ ω, g.sample S j ω ∂law) = contact S g.d (2*g.d) (2*g.d) := by
  have hd := mul_nonneg zero_le_two g.d_pos.le
  have ha : g.sweep j 0 0 ⊆ g.sweep j (-(2*g.d)) 0 :=
    preimage_mono (tube_mono (neg_nonpos.mpr hd) le_rfl _)
  have hb : g.sweep j 0 0 ⊆ g.sweep j 0 (2*g.d) :=
    preimage_mono (tube_mono le_rfl hd _)
  have hu : g.sweep j (-(2*g.d)) 0 ∪ g.sweep j 0 (2*g.d) =
      g.sweep j (-(2*g.d)) (2*g.d) := by
    rw [sweep,sweep,sweep,← preimage_union,tube_union (neg_nonpos.mpr hd) le_rfl hd]
  unfold sample left right contact
  rw [← g.sweep_zero,integral_cmi_sdiff S (g.window_sweep _ _ _) (g.window_sweep _ _ _)
    (g.window_sweep _ _ _) ha hb,hu,g.sweep_mean ht,g.sweep_mean ht,g.sweep_mean ht,
    g.sweep_mean ht,integral_cmi_sdiff S (window_tube _ _ _) (window_tube _ _ _)
      (window_tube _ _ _) (tube_mono (neg_nonpos.mpr hd) le_rfl _) (tube_mono le_rfl hd _),
    tube_union (neg_nonpos.mpr hd) le_rfl hd]

theorem average_bound (hs : Submodular S) (ht : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (ha : Window A) (hb : Window B) (hd : Window D)
    (h : ∀ ω, cmi S (sites ω A) (sites ω B) (sites ω D) ≤
      e + g.sample S true ω + g.sample S false ω) :
    (∫ ω, cmi S (sites ω A) (sites ω B) (sites ω D) ∂law) ≤
      e + 2*excess S g.d (2*g.d) := by
  have hi := g.sample_integrable S true
  have hj := g.sample_integrable S false
  have he : Integrable (fun _ => e) law := integrable_const _
  have hf : Integrable (fun ω => e + g.sample S true ω) law := he.add hi
  have hu := integral_mono (integrable_cmi S ha hb hd) (hf.add hj) h
  simp only [Pi.add_def] at hu
  rw [integral_add hf hj,integral_add he hi,integral_const,probReal_univ,one_smul,
    g.sample_mean ht,g.sample_mean ht] at hu
  have hw := mul_nonneg zero_le_two g.d_pos.le
  linarith only [hu,contact_le_excess hs ht hp g.d hw hw]

end UniqueCFT.Geometry.Crown.Layout
end
