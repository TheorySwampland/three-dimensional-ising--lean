module

public import UniqueCFT.Entropy.Contact.Interior
public import UniqueCFT.Lattice.ContactTransfer.Closure
public import UniqueCFT.Lattice.ContactTransfer.Physical
public import UniqueCFT.Lattice.ContactTransfer.Sampling
public import UniqueCFT.Lattice.Strip.Window.Subselection

/-! Finite Gibbs trials on moving disks and separated probes. Strong
comparison on compact subwindows is enough. We pass to a single
diagonal selection and then rotate the recovered test, keeping the
lattice displacement in the geometry. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep PulseWord.Algebra StripWindow Planar
open Coupling (globalGerm)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter MeasureTheory Metric Set
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a N s : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (D : Records μ)
    {A B L R : Set ℂ} {r u v : ℝ} {ω : Circle × ℂ}

include hμ

/-- Recovery from strict interior coverage on the two sides. -/
theorem recovers_of_interior (P : ℕ → Pair) (θ : Circle)
    (ha : IsOpen A) (hb : IsOpen B) (ha' : Bornology.IsBounded A) (hb' : Bornology.IsBounded B)
    (hd : Disjoint A B) (hi : ContainsInterior a (fun n => (P n).first) θ A)
    (hj : ContainsInterior a (fun n => (P n).second) θ B) :
    Recovers P (vacuum globalGerm μ.toMeasure) (D.net A) (D.net B) := by
  have hm := D.local_of_limit (ν := ν) hμ
  have hc := D.circleCover_of_limit (ν := ν) hμ 1
  obtain ⟨p,hp⟩ := exists_probe_exhaustion ha
  obtain ⟨q,hq⟩ := exists_probe_exhaustion hb
  apply Recovers.of_inner (hp.inner hm.isotone hc ha ha' _) (hq.inner hm.isotone hc hb hb' _)
    (hm.locality hd)
  intro i j
  have he := hd.mono (hp.subset i) (hq.subset j)
  have ht := Interior.recovers_of_limit (ν := ν) hμ D P (he.preimage (rotation θ))
    (hi _ (hp.inside i)) (hj _ (hq.inside j))
  obtain ⟨w,hw,hm⟩ := (D.rigid_of_limit (ν := ν) hμ).rotate θ
  rw [hm _ (hp.open_set i) (ha'.subset (hp.subset i)),
    hm _ (hq.open_set j) (hb'.subset (hq.subset j))] at ht
  apply Recovers.of_conjugate w
  rwa [hw]

omit hμ in
theorem disk_disjoint (h : DiskProbe r R) : Disjoint (ball 0 r) R := by
  obtain ⟨_,_,he⟩ := h.inside
  exact Set.disjoint_left.mpr fun _ hd hr => (he (subset_closure hr)).2 (ball_subset_closedBall hd)

variable (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
include hN ha

theorem disk_recovers (hω : ω.2 ∈ cell) (hr : DiskProbe r R) (hs : Tendsto s atTop (𝓝 r)) :
    Recovers (diskPair R N s ω) (vacuum globalGerm μ.toMeasure) (D.net (ball 0 r)) (D.net R) := by
  obtain ⟨hi,hj⟩ := disk_contains hN ha hω hs hr
  exact recovers_of_interior (ν := ν) hμ D _ ω.1 isOpen_ball hr.open_set isBounded_ball
    hr.window.bounded (disk_disjoint hr) hi hj

theorem joint_recovers (hω : ω.2 ∈ cell) (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ArmProbe r u v L R) (hl : IsOpen L) (ho : IsOpen R) (hs : Tendsto s atTop (𝓝 r)) :
    Recovers (testPair R (diskAndLeft L N s) N ω) (vacuum globalGerm μ.toMeasure) (D.net R)
      (join (D.net (ball 0 r)) (D.net L)) := by
  obtain ⟨hi,hj⟩ := joint_contains hN ha hω hs hu hv h hl ho
  have hd : Disjoint R (ball 0 r ∪ L) := disjoint_union_right.mpr
    ⟨(disk_disjoint ⟨hr,ho,0,v,h.right_inside⟩).symm,
      ((left_right_disjoint r hu hv).mono (subset_closure.trans h.left_inside)
        (subset_closure.trans h.right_inside)).symm⟩
  have hm := (D.local_of_limit (ν := ν) hμ).isotone
  exact (recovers_of_interior (ν := ν) hμ D _ ω.1 ho (isOpen_ball.union hl) h.right.bounded
    (isBounded_ball.union h.left.bounded) hd hi hj).mono le_rfl
      (join_le.mpr ⟨hm subset_union_left,hm subset_union_right⟩)

end UniqueCFT.ContactTransfer
end
