module

public import UniqueCFT.Conformal.Radial.MarkShift
public import UniqueCFT.Conformal.Radial.ProductLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Arbitrary finite blocks of unit-radius marks. Shifting the
origin to a selected center leaves the other marks in one common
bounded region outside a large intermediate ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory

namespace Mark

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p m μ) {ι : Type*}

def located (u : ι → Space μ) (z : ι → Site) (j : ι) : Ambient μ :=
  shiftLp hμ (latticePoint 1 (z j)) (u j).val

def Joined (u : ι → Space μ) (z : ι → Site) (S : Finset ι) (G : Ambient μ) : Prop :=
  G =ᵐ[μ.toMeasure] (fun X => ∏ j ∈ S, located hμ u z j X)

def recenter (z : ι → Site) (i : ι) : ι → Site := fun j => z j - z i

def Spaced (k : ℕ) (z : ι → Site) : Prop :=
  ∀ i j, i ≠ j → 8*(k:ℝ)+1 ≤ radius (latticePoint 1 (recenter z i j))

theorem Spaced.recentered {k : ℕ} {z : ι → Site} (hz : Spaced k z) (j : ι) :
    Spaced k (recenter z j) := by
  intro x y hxy
  rw [recenter,recenter,recenter,sub_sub_sub_cancel_right]
  exact hz x y hxy

theorem located_local (u : ι → Space μ) (z : ι → Site) (j : ι) :
    located hμ u z j ∈ localSpace μ (insideAt (latticePoint 1 (z j)) 1) := by
  refine localSpace_mono μ ?_
    (shiftLp_local hμ _ (below_inside μ (u j).property))
  rintro _ ⟨x,hx,rfl⟩
  simpa only [insideAt,Set.mem_ofPred_eq,add_sub_cancel_right] using
    (show radius x < 1 from hx)

theorem located_bound {u : ι → Space μ} {C : ι → ℝ} (hb : ∀ j, Essential (u j) (C j))
    (z : ι → Site) (j : ι) :
    ∀ᵐ X ∂μ.toMeasure, |located hμ u z j X| ≤ C j := by
  let c := latticePoint 1 (z j)
  filter_upwards [shift_ae hμ c (u j).val,(shift_preserving hμ c).quasiMeasurePreserving.ae (hb j)]
    with X hx hy
  exact (congrArg abs hx).trans_le hy

theorem exists_joined {u : ι → Space μ} {C : ι → ℝ} (hb : ∀ j, Essential (u j) (C j))
    (z : ι → Site) (S : Finset ι) :
    ∃ G : Ambient μ, Joined hμ u z S G := by
  obtain ⟨G,hG,_⟩ := bounded_product S (located hμ u z) (fun j => ⟨C j,located_bound hμ hb z j⟩)
  exact ⟨G,hG⟩

variable {hμ} {u : ι → Space μ} {C : ι → ℝ} {z : ι → Site} {G H : Ambient μ}
    {S : Finset ι} {k : ℕ} {i : ι}

theorem Joined.bound (hg : Joined hμ u z S G) (hb : ∀ j, Essential (u j) (C j)) :
    ∀ᵐ X ∂μ.toMeasure, |G X| ≤ ∏ j ∈ S, C j := by
  filter_upwards [hg,bounded_product_bound S _ C (located_bound hμ hb z)] with X hx hy
  rwa [hx]

theorem Joined.local_of {U : Set (Point 2)} (hg : Joined hμ u z S G)
    (hl : ∀ j ∈ S, located hμ u z j ∈ localSpace μ U) : G ∈ localSpace μ U :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((local_product_measurable S _ hl).congr (Filter.EventuallyEq.symm hg))

theorem Joined.window (hg : Joined hμ u z S G) :
    ∃ V, Bornology.IsBounded V ∧ G ∈ localSpace μ V := by
  let V := fun j => insideAt (latticePoint 1 (z j)) 1
  refine ⟨⋃ j ∈ (↑S : Set ι), V j,(Bornology.isBounded_biUnion S.finite_toSet).mpr
    (fun _ _ => bounded_window _),hg.local_of ?_⟩
  exact fun j hj => localSpace_mono μ (Set.subset_iUnion₂_of_subset j hj Set.Subset.rfl)
    (located_local hμ u z j)

theorem Joined.outside_of (hg : Joined hμ u (recenter z i) S G)
    (hz : Spaced k z) (hi : i ∉ S) : G ∈ localSpace μ (outside (8*(k:ℝ))) := by
  apply hg.local_of
  intro j hj
  refine localSpace_mono μ ?_ (located_local hμ u (recenter z i) j)
  intro x hx
  let c := latticePoint 1 (recenter z i j)
  have hd : radius (x-c) < 1 := hx
  rw [radius_sub] at hd
  have hh := radius_triangle c x 0
  rw [sub_zero,sub_zero] at hh
  have hm : 8*(k:ℝ)+1 ≤ radius c := hz i j (by rintro rfl; exact hi hj)
  change 8*(k:ℝ) < radius x
  linarith only [hd,hh,hm]

theorem Joined.shift_back (hg : Joined hμ u z S G)
    (hh : Joined hμ u (recenter z i) S H) :
    G = shiftLp hμ (latticePoint 1 (z i)) H := by
  let c := latticePoint 1 (z i)
  have he (j : ι) : located hμ u z j = shiftLp hμ c (located hμ u (recenter z i) j) := by
    rw [located,located,shiftLp_add]
    have ha : c + latticePoint 1 (recenter z i j) = latticePoint 1 (z j) := by
      funext x
      simp [c,latticePoint,recenter]
    rw [ha]
  apply Lp.ext
  filter_upwards [hg,shift_ae hμ c H,(shift_preserving hμ c).quasiMeasurePreserving.ae hh,
    (eventually_all_finset S).mpr (fun j _ => shift_ae hμ c (located hμ u (recenter z i) j))]
    with X hX hY hZ hJ
  rw [hX,hY,Function.comp_apply,hZ]
  exact Finset.prod_congr rfl fun j hj => (congrArg (fun F : Ambient μ => F X) (he j)).trans
    (hJ j hj)

theorem Joined.at_center [DecidableEq ι] (hi : i ∉ S)
    (hh : Joined hμ u (recenter z i) (insert i S) H)
    (hg : Joined hμ u (recenter z i) S G) :
    H =ᵐ[μ.toMeasure] fun X => (u i).val X * G X := by
  have hzero : latticePoint 1 (recenter z i i) = 0 := by
    funext x
    simp [recenter,latticePoint]
  filter_upwards [hh,hg] with X hX hY
  rw [hX,hY,Finset.prod_insert hi,located,hzero,shiftLp_zero]

end Mark
end UniqueCFT.Radial
end
