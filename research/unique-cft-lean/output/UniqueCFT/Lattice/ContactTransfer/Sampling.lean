module

public import UniqueCFT.Lattice.ContactTransfer.Margin

/-! Exact site membership for the two tests of a contact increment,
including removal of the artificial clipping in the second coordinate.
The exchange of physical and displaced coordinates is only used after
a strict margin has been chosen. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep StripWindow QFTModel.Ising3D Filter Metric Set
open scoped Topology

variable {a N s : ℕ → ℝ} {r t u v : ℝ} {ω : Circle × ℂ} {L R Q : Set ℂ}

theorem disk_sampling (hN : Tendsto N atTop atTop) (hs : Tendsto s atTop (𝓝 r))
    (hr : DiskProbe r R) (ω : Circle × ℂ) :
    ∀ᶠ n in atTop, ∀ i : PlaneSite,
      (i ∈ (diskPair R N s ω n).first ↔ (N n)⁻¹ • position ω i ∈ ball 0 (s n)) ∧
      (i ∈ (diskPair R N s ω n).second ↔ (N n)⁻¹ • position ω i ∈ R) := by
  obtain ⟨x,y,hi⟩ := hr.inside
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    hs.eventually (eventually_subset_openWing hr.window hi)] with n hp hn
  intro i
  simp only [diskPair,pair,Finset.mem_sdiff,mem_sites isBounded_ball,
    mem_sites (hr.window.magnify hp).bounded,mem_disk_iff hp,mem_magnify_iff hp]
  exact ⟨trivial,⟨And.left,fun h => ⟨h,fun hc => (hn h).2 (ball_subset_closedBall hc)⟩⟩⟩

theorem joint_sampling (hN : Tendsto N atTop atTop) (hs : Tendsto s atTop (𝓝 r))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ArmProbe r u v L R) (ω : Circle × ℂ) :
    ∀ᶠ n in atTop, ∀ i : PlaneSite,
      (i ∈ (testPair R (diskAndLeft L N s) N ω n).first ↔ (N n)⁻¹ • position ω i ∈ R) ∧
      (i ∈ (testPair R (diskAndLeft L N s) N ω n).second ↔
        (N n)⁻¹ • position ω i ∈ ball 0 (s n) ∪ L) := by
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    hs.eventually (eventually_subset_openWing h.right h.right_inside)] with n hp hn
  have hd := (left_right_disjoint r hu hv).mono (subset_closure.trans h.left_inside)
    (subset_closure.trans h.right_inside)
  intro i
  simp only [testPair,diskAndLeft,pair,Finset.mem_sdiff,
    mem_sites (isBounded_ball.union (h.left.magnify hp).bounded),
    mem_sites (h.right.magnify hp).bounded,mem_union,mem_disk_iff hp,mem_magnify_iff hp]
  refine ⟨trivial,⟨And.left,fun ha => ⟨ha,?_⟩⟩⟩
  intro hr
  rcases ha with ha | ha
  · exact (hn hr).2 (ball_subset_closedBall ha)
  · exact Set.disjoint_left.mp hd ha hr

theorem disk_contains (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    (hω : ω.2 ∈ cell) (hs : Tendsto s atTop (𝓝 r)) (hr : DiskProbe r R) :
    ContainsInterior a (fun n => (diskPair R N s ω n).first) ω.1 (ball 0 r) ∧
    ContainsInterior a (fun n => (diskPair R N s ω n).second) ω.1 R := by
  have he := disk_sampling hN hs hr ω
  exact ⟨containsInterior (F := ball 0) hN ha hω hs isOpen_movingBall isBounded_ball
    (he.mono fun _ hn i => (hn i).1.mpr),
    containsInterior (F := fun _ => R) hN ha hω hs (hr.open_set.preimage continuous_snd)
      hr.window.bounded (he.mono fun _ hn i => (hn i).2.mpr)⟩

theorem joint_contains (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    (hω : ω.2 ∈ cell) (hs : Tendsto s atTop (𝓝 r)) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ArmProbe r u v L R) (hl : IsOpen L) (hr : IsOpen R) :
    ContainsInterior a (fun n => (testPair R (diskAndLeft L N s) N ω n).first) ω.1 R ∧
    ContainsInterior a (fun n => (testPair R (diskAndLeft L N s) N ω n).second) ω.1
      (ball 0 r ∪ L) := by
  have he := joint_sampling hN hs hu hv h ω
  exact ⟨containsInterior (F := fun _ => R) hN ha hω hs (hr.preimage continuous_snd)
    h.right.bounded (he.mono fun _ hn i => (hn i).1.mpr),
    containsInterior (F := fun t => ball 0 t ∪ L) hN ha hω hs
      (isOpen_movingBall.union (hl.preimage continuous_snd))
      (isBounded_ball.union h.left.bounded) (he.mono fun _ hn i => (hn i).2.mpr)⟩

theorem disk_within (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    (hω : ω.2 ∈ cell) (hs : Tendsto s atTop (𝓝 r)) (hr : DiskProbe r R)
    (ht : r < t) (hQ : IsOpen Q) (hi : closure R ⊆ Q) :
    Germ.Within a (fun n => (diskPair R N s ω n).first) (rotation ω.1 ⁻¹' ball 0 t) ∧
    Germ.Within a (fun n => (diskPair R N s ω n).second) (rotation ω.1 ⁻¹' Q) := by
  have he := disk_sampling hN hs hr ω
  obtain ⟨d,hd,hd'⟩ := exists_between ht
  refine ⟨within_of_margin (A := ball 0 d) hN ha hω isOpen_ball isBounded_ball
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball hd')) ?_,
    within_of_margin hN ha hω hQ hr.window.bounded hi (he.mono fun _ hn i => (hn i).2.mp)⟩
  filter_upwards [he,hs.eventually_lt_const hd] with n hn hs
  exact fun i hi => ball_subset_ball hs.le ((hn i).1.mp hi)

end UniqueCFT.ContactTransfer
end
