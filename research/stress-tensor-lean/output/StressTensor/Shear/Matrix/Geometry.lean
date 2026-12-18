module

public import StressTensor.Shear.Matrix.Representation
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Tactic.Linarith

/-! A fixed family of disjoint balls reserves room for moving a point
or resolving it into a cluster while all other insertions stay fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open Filter UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical Topology

variable {S C T : Finset (Point 2)} {r b R : ℝ}

def uniform (b R : ℝ) : Cut where
  width _ := b
  limit := R

theorem uniform_exists (T : Finset (Point 2)) :
    ∃ b R : ℝ, 0 < b ∧ Fits T (uniform b R) := by
  have hd : ∀ᶠ b : ℝ in 𝓝 0, ∀ z ∈ T, ∀ w ∈ T, z ≠ w → b+b ≤ radius (z-w) := by
    refine (eventually_all_finset T).mpr fun z _ => ?_
    refine (eventually_all_finset T).mpr fun w _ => ?_
    by_cases h : z = w
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have hp := UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr h)
    have he : ∀ᶠ b : ℝ in 𝓝 0, b+b < radius (z-w) :=
      (continuous_id.add continuous_id).continuousAt.eventually_lt_const (by simpa using hp)
    exact he.mono fun _ he _ => he.le
  obtain ⟨b,hb,hb'⟩ := ((hd.filter_mono (nhdsWithin_le_nhds :
    𝓝[>] (0:ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  have ho : ∀ᶠ R : ℝ in atTop, ∀ z ∈ T, radius z + b ≤ R :=
    (eventually_all_finset T).mpr fun _ _ => eventually_ge_atTop _
  obtain ⟨R,hR,hR'⟩ := (ho.and (eventually_gt_atTop 0)).exists
  exact ⟨b,R,hb',fun _ _ => hb',hR',hR,hb⟩

structure Placed (C T : Finset (Point 2)) (b r : ℝ) : Prop where
  pos : 0 < r
  near : ∀ z ∈ T, ∃ c ∈ C, r + radius (z-c) ≤ b
  apart : ∀ z ∈ T, ∀ w ∈ T, z ≠ w → r+r ≤ radius (z-w)

def overlay (S : Finset (Point 2)) (b R r : ℝ) : Cut where
  width z := if z ∈ S then b else r
  limit := R

theorem Fits.shrink {d : Cut} (h : Fits (S ∪ C) d) : Fits S d := by
  have hs : S ⊆ S ∪ C := Finset.subset_union_left
  exact ⟨fun z hz => h.positive z (hs hz),h.limit,fun z hz => h.outer z (hs hz),
    fun z hz w hw => h.apart z (hs hz) w (hs hw)⟩

theorem Placed.distance (h : Placed C T b r) (hd : Disjoint S C)
    (ha : Fits (S ∪ C) (uniform b R)) {z w : Point 2} (hz : z ∈ S) (hw : w ∈ T) :
    b+r ≤ radius (z-w) := by
  obtain ⟨c,hc,he⟩ := h.near w hw
  have hn : z ≠ c := fun h => Finset.disjoint_left.mp hd hz (h.symm ▸ hc)
  have hp : b+b ≤ radius (z-c) := ha.apart z (Finset.mem_union_left _ hz) c
    (Finset.mem_union_right _ hc) hn
  linarith only [hp,he,radius_triangle z w c]

theorem Placed.disjoint (h : Placed C T b r) (hd : Disjoint S C)
    (ha : Fits (S ∪ C) (uniform b R)) : Disjoint S T := by
  apply Finset.disjoint_left.mpr
  intro z hz hw
  have hh := h.distance hd ha hz hw
  rw [sub_self,show radius (0:Point 2) = 0 by simp [radius]] at hh
  exact (add_pos (show 0 < b from ha.shrink.positive z hz) h.pos).not_ge hh

theorem Placed.fits (h : Placed C T b r) (hd : Disjoint S C)
    (ha : Fits (S ∪ C) (uniform b R)) : Fits (S ∪ T) (overlay S b R r) := by
  have hn {z : Point 2} (hz : z ∈ T) : z ∉ S := Finset.disjoint_right.mp (h.disjoint hd ha) hz
  refine ⟨?_,ha.limit,?_,?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · simpa [overlay,hz,uniform] using ha.shrink.positive z hz
    · simpa [overlay,hn hz] using h.pos
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · simpa [overlay,hz,uniform] using ha.shrink.outer z hz
    · obtain ⟨c,hc,he⟩ := h.near z hz
      have hh : radius c + b ≤ R := ha.outer c (Finset.mem_union_right _ hc)
      have hi := radius_triangle z c 0
      rw [sub_zero,sub_zero] at hi
      simp only [overlay,ite_eq_right (hn hz)]
      linarith only [hi,he,hh]
  intro z hz w hw hne
  rcases Finset.mem_union.mp hz with hz | hz <;> rcases Finset.mem_union.mp hw with hw | hw
  · simpa [uniform,overlay,hz,hw] using ha.shrink.apart z hz w hw hne
  · simpa [overlay,hz,hn hw] using h.distance hd ha hz hw
  · rw [radius_sub,add_comm]
    simpa [overlay,hw,hn hz] using h.distance hd ha hw hz
  · simpa [overlay,hn hz,hn hw] using h.apart z hz w hw hne

end StressTensor.Shear.Element
end
