module

public import UniqueCFT.Lattice.Loop.ContactHole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
The local components live in disjoint transverse boxes. Each box is
within four bridge radii of its marked height and the ordered heights
differ by at least one quarter in physical units.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Curve

variable {ρ m D : ℝ} {o i : Bool} {z w : ℂ}

private theorem right_bounds (hz : z ∈ rightArm ρ (ρ*3)) :
    0 < z.re ∧ z.re < 4*ρ ∧ |z.im| < ρ := by
  obtain ⟨⟨hy,hl,hu⟩,hn⟩ := hz
  refine ⟨?_,by linarith only [hu,chord_le hy],hy⟩
  by_contra! hh
  apply hn
  apply ball_subset_closedBall
  rw [← Complex.ofReal_zero,← tube_singleton,mem_tube]
  exact ⟨hy,hl,by linarith only [hh,chord_pos hy]⟩

private theorem left_bounds (hz : z ∈ leftArm ρ (ρ*3)) :
    z.re < 0 ∧ -(4*ρ) < z.re ∧ |z.im| < ρ := by
  obtain ⟨⟨hy,hl,hu⟩,hn⟩ := hz
  refine ⟨?_,by linarith only [hl,chord_le hy],hy⟩
  by_contra! hh
  apply hn
  apply ball_subset_closedBall
  rw [← Complex.ofReal_zero,← tube_singleton,mem_tube]
  exact ⟨hy,by linarith only [hh,chord_pos hy],hu⟩

theorem outerPiece_bound (hz : z ∈ outerPiece m D ρ o i) :
    0 < orient i (side m z) ∧ |side m z| < 4*ρ ∧ |height m o z-D| < 2*ρ := by
  rw [outerPiece,mem_preimage] at hz
  split at hz
  · next he =>
      have ht := right_bounds hz
      rw [(outerFrame_coord m D ρ o z).1,(outerFrame_coord m D ρ o z).2] at ht
      subst i
      refine ⟨ht.1,?_,?_⟩
      · rw [← abs_orient o,abs_of_pos ht.1]
        exact ht.2.1
      have hh := abs_lt.mp ht.2.2
      exact abs_lt.mpr ⟨by linarith only [hh.1],by linarith only [hh.1,hh.2]⟩
  next he =>
    have ht := left_bounds hz
    rw [(outerFrame_coord m D ρ o z).1,(outerFrame_coord m D ρ o z).2] at ht
    have hne : o = !i := by cases o <;> cases i <;> simp_all
    refine ⟨?_,?_,?_⟩
    · have hh := ht.1
      rwa [hne,orient_not,neg_lt_zero] at hh
    · rw [← abs_orient o,abs_of_neg ht.1]
      linarith only [ht.2.1]
    have hh := abs_lt.mp ht.2.2
    exact abs_lt.mpr ⟨by linarith only [hh.1],by linarith only [hh.1,hh.2]⟩

namespace Board

variable (p : Board) {k j : ℕ}

def location (k : ℕ) := orient (reverseRay k) (if inward k then p.L else p.D)

theorem location_abs (k : ℕ) : |p.location k| ≤ 18 := by
  rw [location,abs_orient]
  split
  · rw [abs_of_nonneg (by linarith only [p.lower] : 0 ≤ p.L)]
    linarith only [p.lower_le]
  rw [abs_of_nonneg (by linarith only [p.lower,p.step] : 0 ≤ p.D)]
  exact p.upper

theorem location_gap (hj : j < k) (hk : k < p.count) :
    1/4 ≤ |p.location k - p.location j| := by
  have hu : k < 4 := hk.trans_le p.count_le
  by_contra! hh
  obtain ⟨ha,hb⟩ := abs_lt.mp hh
  interval_cases k <;> interval_cases j <;>
    norm_num [location,orient,reverseRay,inward] at ha hb <;>
    linarith only [ha,hb,p.lower,p.step]

theorem piece_sign (hz : z ∈ p.piece i k) : 0 < orient i (side p.m z) := by
  unfold piece at hz
  split at hz
  · exact (half_pos p.pos).trans hz.1
  exact (outerPiece_bound hz).1

theorem distinct_ends : Disjoint (p.rail.ends false) (p.rail.ends true) := by
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨_,_,hz⟩ := mem_iUnion₂.mp hz
  obtain ⟨_,_,hw⟩ := mem_iUnion₂.mp hw
  have hh : 0 < side p.m z := p.piece_sign hz
  have hu : 0 < -side p.m z := p.piece_sign hw
  exact hh.not_ge (neg_pos.mp hu).le

theorem location_near (hz : z ∈ p.rail.gate.group k) :
    |side p.m z| < 4*p.ρ ∧ |projection z p.m - p.location k| < 4*p.ρ := by
  have he (t : ℝ) : |projection z p.m - orient (reverseRay k) t| =
      |height p.m (reverseRay k) z - t| := by
    have hv : orient (reverseRay k) (orient (reverseRay k) t) = t := by
      cases reverseRay k <;> simp [orient]
    rw [← orient_dist (reverseRay k),hv]
    rfl
  rw [location,he]
  change z ∈ p.piece false k ∪ p.base k ∪ p.piece true k at hz
  unfold piece base at hz
  split at hz
  · next h =>
      rw [ite_eq_left h]
      have hpiece {i} (hi : z ∈ innerPiece p.m p.L p.ρ (reverseRay k) i) :
          |side p.m z| < 4*p.ρ ∧ |height p.m (reverseRay k) z-p.L| < 4*p.ρ := by
        refine ⟨?_,hi.2.2⟩
        rw [← abs_orient i,abs_of_pos ((half_pos p.pos).trans hi.1)]
        linarith only [hi.2.1,p.pos]
      rcases hz with (hz|hz)|hz
      · exact hpiece hz
      · exact ⟨by linarith only [hz.1,p.pos],hz.2.1⟩
      exact hpiece hz
  next h =>
    rw [ite_eq_right h]
    have hpiece {i} (hi : z ∈ outerPiece p.m p.D p.ρ (reverseRay k) i) :
        |side p.m z| < 4*p.ρ ∧ |height p.m (reverseRay k) z-p.D| < 4*p.ρ := by
      obtain ⟨_,hx,hy⟩ := outerPiece_bound hi
      exact ⟨hx,by linarith only [hy,p.pos]⟩
    rcases hz with (hz|hz)|hz
    · exact hpiece hz
    · obtain ⟨hx,hy⟩ := outerBase_bound hz
      have hh := abs_lt.mp hy
      exact ⟨by linarith only [hx,p.pos],abs_lt.mpr
        ⟨by linarith only [hh.1,p.pos],by linarith only [hh.2,p.pos]⟩⟩
    exact hpiece hz

theorem group_bound (hz : z ∈ p.rail.gate.group k) : ‖z‖ ≤ 20 := by
  obtain ⟨hx,hy⟩ := p.location_near hz
  have ht : ‖z‖ ≤ |side p.m z| + |projection z p.m| := norm_le_axes p.m false z
  have hu := abs_le.mp (p.location_abs k)
  have hs : |projection z p.m| ≤ 18+4*p.ρ := abs_le.mpr
    ⟨by linarith only [hu.1,(abs_lt.mp hy).1],by linarith only [hu.2,(abs_lt.mp hy).2]⟩
  linarith only [ht,hx,hs,p.tiny]

theorem group_dist (hk : k < p.count) (hz : z ∈ p.rail.gate.group k)
    (hj : j < k) (hw : w ∈ p.rail.gate.group j) : p.δ ≤ dist z w := by
  by_contra! hn
  have hd : |projection z p.m - projection w p.m| < p.δ := (height_dist p.m false z w).trans_lt hn
  obtain ⟨ha,hb⟩ := abs_lt.mp (p.location_near hz).2
  obtain ⟨hc,he⟩ := abs_lt.mp (p.location_near hw).2
  apply (p.location_gap hj hk).not_gt
  rw [abs_lt]
  constructor <;> linarith only [ha,hb,hc,he,(abs_lt.mp hd).1,(abs_lt.mp hd).2,p.tiny,p.thin]

theorem group_before (hw : w ∈ p.rail.gate.before k) :
    ∃ j < k, w ∈ p.rail.gate.group j := by
  rcases hw with (hw|hw)|hw
  · obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hw
    exact ⟨j,hj,Or.inl (Or.inl hx)⟩
  · obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hw
    exact ⟨j,hj,Or.inl (Or.inr hx)⟩
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hw
  exact ⟨j,hj,Or.inr hx⟩

theorem groups (k : ℕ) (hk : k < p.count) :
    p.rail.gate.separated (p.rail.gate.group k) (p.rail.gate.before k) := by
  left
  intro z hz _
  refine ⟨p.group_bound hz,?_⟩
  intro w hw _
  obtain ⟨j,hj,ht⟩ := p.group_before hw
  exact p.group_dist hk hz hj ht

end Board
end UniqueCFT.Entropy.Sweep.ArcLoop
end
