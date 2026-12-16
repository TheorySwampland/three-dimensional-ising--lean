module

public import UniqueCFT.Lattice.Inner.Rectangle.Fees
public import UniqueCFT.Entropy.Inner.Rectangle.Finite
public import UniqueCFT.Entropy.Inner.Rectangle.Average

/-! Box exhaustion at a fixed origin and angle. The finite estimate
uses the same observation frame for the rectangle and both disks. Only
after passing to the infinite plane law are the frames averaged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open Filter Bornology QFTModel.Ising3D
open scoped Topology

abbrev profile (n : ℕ) := Pinned.profile (planeBoxLaw n) (planeBox n)

theorem clip_eventually {A : Set ℂ} (ha : IsBounded A) (ω : Circle × ℂ) :
    ∀ᶠ n in atTop, clip (planeBox n) (position ω) A = sites ω A := by
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop (sites ω A))] with n hn
  ext i
  rw [mem_clip,← mem_sites ha]
  exact and_iff_right_of_imp fun hi => hn hi

theorem frame_limit (ν : CriticalState) {A B D : Set ℂ} (ha : Window A) (hb : Window B)
    (hd : Window D) (ω : Circle × ℂ) :
    Tendsto (fun n => cmi (profile n ∅) (clip (planeBox n) (position ω) A)
      (clip (planeBox n) (position ω) B) (clip (planeBox n) (position ω) D)) atTop
      (𝓝 (cmi (planeEntropy ν) (sites ω A) (sites ω B) (sites ω D))) := by
  refine (tendsto_planeBoxCmi ν _ _ _).congr' ?_
  filter_upwards [clip_eventually ha.bounded ω, clip_eventually hb.bounded ω,
    clip_eventually hd.bounded ω] with n h₁ h₂ h₃
  rw [← h₁,← h₂,← h₃,cmi,cmi]
  have hu := sub (planeBox n) (position ω)
  unfold profile
  rw [Pinned.profile_unpinned _ (Finset.union_subset (hu A) (hu B)),
    Pinned.profile_unpinned _ (Finset.union_subset (hu B) (hu D)),
    Pinned.profile_unpinned _ (hu B),
    Pinned.profile_unpinned _ (Finset.union_subset (Finset.union_subset (hu A) (hu B)) (hu D))]

theorem frame_gap (ν : CriticalState) (s : ℝ) (ω : Circle × ℂ) :
    Tendsto (fun n => firstGap (planeBox n) (position ω) (profile n ∅) s) atTop
      (𝓝 (gap (planeEntropy ν) s ω)) := by
  have hm : Window (middle s) := window_strip _ _ _
  have hw (i : Bool) : Window (panel s i) := by cases i <;> exact window_strip _ _ _
  exact frame_limit ν ((hw false).sdiff hm) hm ((hw true).sdiff hm) ω

theorem frame_disk (ν : CriticalState) (s : ℝ) (ω : Circle × ℂ) (j : Bool) :
    Tendsto (fun n => diskGap (planeBox n) (position ω) (profile n ∅) s j) atTop
      (𝓝 (localCost (planeEntropy ν) s j ω)) := by
  have h := window_lift s j
  exact frame_limit ν ((h _ 0).sdiff (h 0 0)) (h 0 0) ((h 0 _).sdiff (h 0 0)) ω

variable {s C d₀ : ℝ}

theorem frame_bound (ν : CriticalState) (h : PlaneRectangleDomination C d₀)
    (hC : 0 ≤ C) (hs : 0 < s) (hd : d₀ ≤ s) (ω : Circle × ℂ) :
    gap (planeEntropy ν) s ω ≤
      14*(C*10003) + localCost (planeEntropy ν) s true ω + localCost (planeEntropy ν) s false ω := by
  apply le_of_tendsto_of_tendsto (frame_gap ν s ω)
    (((frame_disk ν s ω true).const_add _).add (frame_disk ν s ω false))
  filter_upwards [fees h hC hs hd ω] with n hn
  exact finite (Pinned.law _ _) hn hs

theorem large (ν : CriticalState) (h : PlaneRectangleDomination C d₀)
    (hC : 0 ≤ C) (hs : 0 < s) (hd : d₀ ≤ s) :
    wingGap (planeEntropy ν) (panel s false) (panel s true) ≤
      14*(C*10003) + 2*excess (planeEntropy ν) (10*s) (1000*(10*s)) :=
  average_le (planeEntropy_submodular ν) (planeEntropy_translation ν) (planeEntropy_nonneg ν)
    hs (frame_bound ν h hC hs hd)

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
