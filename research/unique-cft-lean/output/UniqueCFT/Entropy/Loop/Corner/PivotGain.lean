module

public import UniqueCFT.Entropy.Loop.Corner.PivotTip
public import UniqueCFT.Entropy.Half.Count
import Mathlib.Tactic.Linarith

/-! The conditional information for a pivot sweep on a finite
lattice is charged to two pairs with two tips each. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open MeasureTheory Real

variable {T : ℝ} {b t : ℝ → ℝ} {ω : Circle × ℂ} {U : Finset Site}

private theorem Fits.wing_tipped (h : Fits T b t) (ω : Circle × ℂ) (U : Finset Site) :
    Half.Tipped (position ω) (sites ω (wing T t))
      (sites ω (roof T t) \ (sites ω (wing T t) ∪ sites ω (slit T t)) ∪
        (U \ sites ω (buffer T b t))) (tips T) T := by
  have hv := bounded_roof T t
  have hp := hv.subset (show wing T t ⊆ roof T t from fun _ hz => hz.1)
  have hs := hv.subset (show slit T t ⊆ roof T t from fun _ hz => hz.1)
  intro i hi
  have hz := (mem_sites hp).mp hi
  obtain ⟨p,hm,hp'⟩ := near_tip T (position ω i)
  have hx := hp'.trans (h.wing_bound hz)
  have hy : room T (position ω i).re ≤ T := sub_le_self _ (abs_nonneg _)
  refine ⟨p,hm,by linarith only [hx,hy,hz.2.1],fun j hj => ?_⟩
  have hw : position ω j ∉ buffer T b t ∨
      position ω j ∈ roof T t \ (wing T t ∪ slit T t) := by
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨ha,hc⟩ := Finset.mem_sdiff.mp hj
      exact Or.inr ⟨(mem_sites hv).mp ha,fun hn => hc (Finset.mem_union.mpr
        (hn.imp (mem_sites hp).mpr (mem_sites hs).mpr))⟩
    · exact Or.inl fun hn => (Finset.mem_sdiff.mp hj).2
        ((mem_sites (bounded_buffer T b t)).mpr hn)
  linarith only [hx,h.wing_far hz hw,hz.2.1]

private theorem Fits.slit_tipped (h : Fits T b t) (ω : Circle × ℂ) (U : Finset Site) :
    Half.Tipped (position ω) (sites ω (slit T t)) (U \ sites ω (roof T t)) (tips T) T := by
  have hv := bounded_roof T t
  have hs := hv.subset (show slit T t ⊆ roof T t from fun _ hz => hz.1)
  intro i hi
  have hz := (mem_sites hs).mp hi
  obtain ⟨p,hm,hp⟩ := near_tip T (position ω i)
  have hx := hp.trans (slit_bound hz)
  refine ⟨p,hm,by linarith only [hx,norm_nonneg (position ω i-p)],fun j hj => ?_⟩
  have hw : position ω j ∉ roof T t := fun hn => (Finset.mem_sdiff.mp hj).2
    ((mem_sites hv).mpr hn)
  linarith only [hp,h.slit_far hz hw,norm_nonneg (position ω i-position ω j)]

theorem finite_bound (ν : ProbabilityMeasure (Site → Bool))
    {F : Finset ℂ} {e d : ℝ} (hF : Half.Mesh F) (he : 0 ≤ e) (hd : 1 ≤ d)
    (hT : 0 < T) (h : Fits T b t)
    (hb : Half.DiskBudget U (Pinned.profile ν U) (position ω) e d)
    (hE : sites ω (buffer T b t) ⊆ U) :
    sample (finiteEntropy ν U) T b t ω ≤ 2 * Half.tipCost F d e * (1 + log (2 + T)) := by
  let A := sites ω (added T b t)
  let V := sites ω (roof T t)
  let E := sites ω (buffer T b t)
  let P := sites ω (wing T t)
  let H := sites ω (slit T t)
  let Q := V \ (P ∪ H) ∪ (U \ E)
  have hv := bounded_roof T t
  have hp : wing T t ⊆ roof T t := fun _ hz => hz.1
  have hs : slit T t ⊆ roof T t := fun _ hz => hz.1
  have h₁ : A ⊆ P := sites_mono (hv.subset hp) h.added_wing ω
  have h₂ : P ⊆ V := sites_mono hv hp ω
  have h₃ : H ⊆ V := sites_mono hv hs ω
  have h₄ : V ⊆ E := sites_mono (bounded_buffer T b t) (roof_buffer T b t) ω
  have h₅ : Disjoint P H := Finset.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp (wing_slit T t) ((mem_sites (hv.subset hp)).mp hi)
      ((mem_sites (hv.subset hs)).mp hj)
  have hV : V ⊆ U := h₄.trans hE
  have hQ : Q ⊆ U := Finset.union_subset (Finset.sdiff_subset.trans hV) Finset.sdiff_subset
  have hPQ : Disjoint P Q := Finset.disjoint_union_right.mpr
    ⟨disjoint_sdiff_self_right.mono_left Finset.subset_union_left,
      disjoint_sdiff_self_right.mono_left (h₂.trans h₄)⟩
  have hpur : PureOn (Pinned.profile ν U ∅) U := by
    simpa only [Finset.sdiff_empty] using Pinned.profile_pure ν U ∅
  have hcut := Half.excision (Pinned.profile_submodular ν U ∅) hpur h₁ h₂ h₃ h₄ hE h₅
  have hleft := (Pinned.info_unpinned ν (h₂.trans hV) hQ).trans_le
    ((h.wing_tipped ω U).info_le (tips_card T) ν hF he hd hT (h₂.trans hV) hQ hPQ hb)
  have hh : U \ V ⊆ U := Finset.sdiff_subset
  have hright := (Pinned.info_unpinned ν (h₃.trans hV) hh).trans_le
    ((h.slit_tipped ω U).info_le (tips_card T) ν hF he hd hT (h₃.trans hV) hh
      (disjoint_sdiff_self_right.mono_left h₃) hb)
  have hg : Half.gain (Pinned.profile ν U ∅) A V E = sample (finiteEntropy ν U) T b t ω := by
    rw [Half.gain,Pinned.profile_unpinned ν hV,
      Pinned.profile_unpinned ν (Finset.sdiff_subset.trans hV),
      Pinned.profile_unpinned ν (Finset.sdiff_subset.trans hE),
      Pinned.profile_unpinned ν (Finset.sdiff_subset.trans hE)]
    rfl
  rw [← hg,mul_assoc,two_mul]
  exact hcut.trans (add_le_add hleft hright)

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
