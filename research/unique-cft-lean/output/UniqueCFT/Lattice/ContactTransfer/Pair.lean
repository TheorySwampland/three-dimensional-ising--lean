module

public import UniqueCFT.Entropy.Contact.Sample
public import UniqueCFT.Lattice.Pinned.Disk
public import UniqueCFT.Lattice.Strip.Window.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The smaller term in the contact comparison is controlled by the
concentric disk estimate. There is no rectangularity assumption on the
probe and no uniformity requirement for the finite-volume threshold. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Entropy.Partition StripWindow
open QFTModel.Ising3D Filter MeasureTheory Metric Set
open scoped Topology

variable {r u v : ℝ} {L R : Set ℂ} {s N : ℕ → ℝ}

/-- Clip the second input only to define a disjoint pair at all indices.
The clipping is vacuous for all sufficiently large indices. -/
def pair (A B : Set ℂ) (ω : Circle × ℂ) : Pair :=
  ⟨sites ω A, sites ω B \ sites ω A, disjoint_sdiff_self_right⟩

def jointPair (L R : Set ℂ) (N s : ℕ → ℝ) (ω : Circle × ℂ) (n : ℕ) : Pair :=
  pair (magnify (N n) R) (ball 0 (N n*s n) ∪ magnify (N n) L) ω

def diskPair (R : Set ℂ) (N s : ℕ → ℝ) (ω : Circle × ℂ) (n : ℕ) : Pair :=
  pair (ball 0 (N n*s n)) (magnify (N n) R) ω

theorem pair_eq (ν : CriticalState) {A B : Set ℂ} (ha : Window A) (hb : Window B)
    (hd : Disjoint A B) (ω : Circle × ℂ) :
    (pair A B ω).cost ν = sampleInfo (planeEntropy ν) A B ω := by
  simp only [Pair.cost, pair, sampleInfo,
    Finset.sdiff_eq_self_of_disjoint (sites_disjoint ha hb hd ω).symm]

theorem eventually_pair_eq (ν : CriticalState) (ha : ArmProbe r u v L R)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : Tendsto s atTop (𝓝 r))
    (hN : Tendsto N atTop atTop) :
    ∀ᶠ n in atTop, ∀ ω,
      (jointPair L R N s ω n).cost ν = probeJoint (planeEntropy ν) (N n) (s n) L R ω ∧
      (diskPair R N s ω n).cost ν = probeDisk (planeEntropy ν) (N n) (s n) R ω := by
  have hN' := hN.eventually (eventually_gt_atTop 0)
  have hl := eventually_magnify_subset_wing ha.left ha.left_inside hs hN'
  have hr := eventually_magnify_subset_wing ha.right ha.right_inside hs hN'
  filter_upwards [hl,hr,hN'] with n hl hr hn
  simp only [mul_neg,mul_zero] at hl hr
  intro ω
  have h₁ := (wing_disjoint (N n*s n) (mul_nonneg hn.le hu) (mul_nonneg hn.le hv)).mono hl hr
  have h₂ : Disjoint (magnify (N n) R) (ball 0 (N n*s n)) :=
    Set.disjoint_left.mpr fun _ hz => (hr hz).2
  have h₃ := window_ball 0 (N n*s n)
  have h₄ := ha.right.magnify hn
  constructor
  · exact pair_eq ν h₄ (h₃.union (ha.left.magnify hn)) (disjoint_union_right.mpr ⟨h₂,h₁.symm⟩) ω
  · rw [diskPair,pair_eq ν h₃ h₄ h₂.symm,probeDisk,sampleInfo,sampleInfo,cmi_symm]

/-- A single positive radial margin works for the entire compact probe. -/
theorem probe_gap (ha : Window R) (ha' : closure R ⊆ openWing r u v) :
    ∃ w : ℝ, 0 < w ∧ ∀ z ∈ R, r + 2*w ≤ ‖z‖ := by
  have he := eventually_subset_openWing ha ha'
  obtain ⟨t,ht,h⟩ := ((show ∀ᶠ t in 𝓝[>] r, r < t from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨(t-r)/2,by linarith,?_⟩
  intro z hz
  have hn := (h hz).2
  rw [mem_closedBall,dist_zero_right,not_le] at hn
  linarith

/-- Product domination is needed only for the pair made of the central
disk and the testing arm. All physical lengths are rescaled by N. -/
theorem controlled_disk (ν : CriticalState) (ha : Window R) (ha' : closure R ⊆ openWing r u v)
    (hr : 0 < r)
    (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop) :
    ∃ C, ∀ ω, Controlled (diskPair R N s ω) C := by
  obtain ⟨C,d,hC,_,hd⟩ := exists_planeDiskDomination ν
  obtain ⟨w,hw,hgap⟩ := probe_gap ha ha'
  have hrw := add_pos hr hw
  refine ⟨Real.exp (C * (1 + (r+w)/w)), ?_⟩
  intro ω
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    (hN.atTop_mul_const hw).eventually (eventually_ge_atTop d),
    hs.eventually_lt_const (show r < r+w by linarith)] with n hn hn' hsn
  let p := diskPair R N s ω n
  have hP (i) (hi : i ∈ p.first) : ‖position ω i‖ ≤ N n * (r+w) := by
    have ht : position ω i ∈ ball 0 (N n*s n) := (mem_sites isBounded_ball).mp hi
    rw [mem_ball,dist_zero_right] at ht
    exact ht.le.trans (mul_le_mul_of_nonneg_left hsn.le hn.le)
  have hQ (i) (hi : i ∈ p.second) :
      N n * (r+w) + N n * w ≤ ‖position ω i‖ := by
    have ht : position ω i ∈ magnify (N n) R :=
      (mem_sites (ha.magnify hn).bounded).mp (Finset.mem_sdiff.mp hi).1
    obtain ⟨z,hz,he⟩ := ht
    rw [← he, norm_smul, Real.norm_eq_abs,abs_of_pos hn,← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hgap z hz]) hn.le
  filter_upwards [p.eventually_fits] with m hm
  have h₁ : p.first ⊆ planeBox m \ ∅ := by
    rw [Finset.sdiff_empty]
    exact Finset.subset_union_left.trans hm
  have h₂ : p.second ⊆ planeBox m \ ∅ := by
    rw [Finset.sdiff_empty]
    exact Finset.subset_union_right.trans hm
  have he := hd m ω _ _ (mul_pos hn hrw) hn' (Finset.empty_subset _) h₁ h₂ p.disjoint
    hP hQ (fun _ => false)
  rw [planePinnedLaw_eq,pinned_empty,Finset.sdiff_empty,mul_div_mul_left _ _ hn.ne'] at he
  exact he

end UniqueCFT.ContactTransfer
end
