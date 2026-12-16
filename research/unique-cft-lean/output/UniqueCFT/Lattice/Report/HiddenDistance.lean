module

public import UniqueCFT.Lattice.Report.HiddenMarginal

/-! A single-cell hidden marginal depends little on the outside
boundary, even when arbitrary common cells in the intermediate ring
are already pinned. The estimate is in the full one-norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Hidden

open QFTModel.Ising3D MeasureTheory Mixing Seam
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {V : Allowed P D} (H : Hidden V)
    {J K : Finset Site} {i : Site} {b c : Site → P.menu.A} {u v : H.Mask}

def Common (J : Finset Site) (b c : Site → P.menu.A) (u v : H.Mask) : Prop :=
  ∀ i ∈ J, b i = c i ∧ u i = v i

theorem split_common {R : Finset Site} (h : H.Common R b c u v) (hr : R ⊆ K) :
    (fun σ => H.evidence (K \ R) c v σ * H.evidence R b u σ) = H.evidence K c v := by
  have he : H.evidence R b u = H.evidence R c v := by
    funext σ
    refine Finset.prod_congr rfl fun j hj => ?_
    exact congrArg₂ (fun b u => H.weight j b u σ) (h j hj).1 (h j hj).2
  rw [he]
  exact funext fun σ => Finset.prod_sdiff (f := fun j => H.weight j (c j) (v j) σ) hr

theorem located {R : Finset Site} (hr : R ⊆ J) (b : Site → P.menu.A) (u : H.Mask) :
    (fun σ => H.evidence (J \ R) b u σ * H.evidence R b u σ) = H.evidence J b u :=
  H.split_common (fun _ _ => ⟨rfl,rfl⟩) hr

theorem kernel_gap {δ : ℝ} (hJ : i ∈ J) (hK : i ∈ K) (hu : u i = none) (hv : v i = none)
    (hb : b i = c i)
    (ht : ∀ f, SpinLocal (cell D i) f → (∀ σ, |f σ| ≤ 1) →
      |weightedMean ν (H.evidence J b u) f - weightedMean ν (H.evidence K c v) f| ≤ δ) :
    (∑ z, |(H.kernel b u hJ hu).mass z - (H.kernel c v hK hv).mass z|) ≤ δ := by
  change (∑ z, |H.marginal i (b i) (H.evidence J b u) z -
    H.marginal i (c i) (H.evidence K c v) z|) ≤ δ
  rw [hb,H.marginal_distance]
  exact pinLaw_distance ((H.evidence_local J b u).mono Finset.subset_union_left)
    ((H.evidence_local K c v).mono Finset.subset_union_right) ht

theorem marginal_bound (hJ : i ∈ J) (hK : i ∈ K) (hu : u i = none) (hv : v i = none)
    (hj : around i 2 ⊆ J) (hk : around i 2 ⊆ K) (h : H.Common (around i 2) b c u v) :
    (∑ z, |(H.kernel b u hJ hu).mass z - (H.kernel c v hK hv).mass z|) ≤ Reach.rate := by
  let R := around i 2
  have hr : safe R i 2 := fun _ hi => mem_around.mpr hi
  apply H.kernel_gap hJ hK hu hv (h i hr.mem).1
  intro f lf hf
  have he := H.located hj b u
  have he' := H.split_common h hk
  have hp : 0 < ∫ σ, H.evidence (J \ R) b u σ * H.evidence R b u σ ∂ν.val.toMeasure := by
    rw [he]
    exact H.mass_pos _ _ _
  have hq : 0 < ∫ σ, H.evidence (K \ R) c v σ * H.evidence R b u σ ∂ν.val.toMeasure := by
    rw [he']
    exact H.mass_pos _ _ _
  rw [← he, ← he']
  exact ScreensRing.local_test (K := fun j => H.weight j (b j) (u j)) V.applies.2.1 hr
    (fun _ _ => H.weight_factor _ _ _) (fun _ _ => H.weight_local _ _ _)
    (fun _ _ => H.weight_nonneg _ _ _) (Instrument.outside_union J K R D)
    ((H.evidence_local _ _ _).mono Finset.subset_union_left)
    ((H.evidence_local _ _ _).mono Finset.subset_union_right)
    (H.evidence_nonneg _ _ _) (H.evidence_nonneg _ _ _) hp hq lf hf

end UniqueCFT.Report.Hidden
end
