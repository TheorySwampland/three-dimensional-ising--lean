module

public import UniqueCFT.Lattice.PlaneConvergence
public import UniqueCFT.Lattice.PlaneSupport
public import UniqueCFT.Entropy.PlaneProfile
public import UniqueCFT.Lattice.PlaneJoint

/-! Thermodynamic limits with a fixed finite record in the actual Ising
plane. Every prescribed branch has positive limiting probability. The
averages retain precisely the original outcome weights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Mutual Filter
open QFTModel.Ising3D (CriticalState)
open scoped Topology

variable (ν : CriticalState) {Z A B : Finset PlaneSite}

theorem tendsto_planePinnedDensity (p : Pattern Z) (hd : Disjoint Z A) :
    Tendsto (fun n => reduction (PinnedLaw (planeBoxLaw n) p) A ((planeBox n \ Z) \ A))
      atTop (𝓝 (localState (PinnedLaw (planeLaw ν) p) A)) :=
  (planeBoxLaw_exteriorMixing ν).tendsto_reduction_pinned (planeBoxLaw_converges ν)
    tendsto_planeBox hd p (planeLaw_weight_pos ν p).ne'

theorem tendsto_planePinnedJoint (p : Pattern Z) (hz : Disjoint Z (A ∪ B))
    (hd : Disjoint A B) :
    Tendsto (fun n => finiteJoint (PinnedLaw (planeBoxLaw n) p) (planeBox n \ Z) hd)
      atTop (𝓝 (localJoint (PinnedLaw (planeLaw ν) p) hd)) := by
  let e := split hd rfl
  have hc : Continuous (fun M : Matrix (Pattern (A ∪ B)) (Pattern (A ∪ B)) ℝ =>
      Matrix.reindex e e M) := continuous_id.matrix_reindex e e
  exact (hc.tendsto _).comp (tendsto_planePinnedDensity ν p hz)

theorem tendsto_planePinnedEntropy (p : Pattern Z) (hd : Disjoint Z A) :
    Tendsto (fun n => finiteEntropy (PinnedLaw (planeBoxLaw n) p) (planeBox n \ Z) A)
      atTop (𝓝 (regionEntropy (PinnedLaw (planeLaw ν) p) A)) :=
  (planeBoxLaw_exteriorMixing ν).tendsto_entropy_pinned (planeBoxLaw_converges ν)
    tendsto_planeBox hd p (planeLaw_weight_pos ν p).ne'

theorem tendsto_planePinnedExterior (p : Pattern Z) (hab : A ⊆ B) (hz : Disjoint Z B) :
    Tendsto (fun n => cmi (finiteEntropy (PinnedLaw (planeBoxLaw n) p) (planeBox n \ Z))
      A ∅ ((planeBox n \ Z) \ B)) atTop
      (𝓝 (regionEntropy (PinnedLaw (planeLaw ν) p) A + regionEntropy (PinnedLaw (planeLaw ν) p) B -
        regionEntropy (PinnedLaw (planeLaw ν) p) (B \ A))) :=
  (planeBoxLaw_exteriorMixing ν).tendsto_exterior_pinned (planeBoxLaw_converges ν)
    tendsto_planeBox hab hz p (planeLaw_weight_pos ν p).ne'

theorem tendsto_planeProfile (Z A : Finset PlaneSite) :
    Tendsto (fun n => Pinned.profile (planeBoxLaw n) (planeBox n) Z A)
      atTop (𝓝 (Pinned.regionProfile (planeLaw ν) Z A)) :=
  Pinned.tendsto_profile (planeBoxLaw_exteriorMixing ν) (planeBoxLaw_converges ν)
    tendsto_planeBox Z A

theorem tendsto_planeProfileInfo (Z A B : Finset PlaneSite) :
    Tendsto (fun n => Partition.info (Pinned.profile (planeBoxLaw n) (planeBox n)) Z A B)
      atTop (𝓝 (Partition.info (Pinned.regionProfile (planeLaw ν)) Z A B)) :=
  Pinned.tendsto_info (planeBoxLaw_exteriorMixing ν) (planeBoxLaw_converges ν)
    tendsto_planeBox Z A B

theorem tendsto_planeProfileExterior (hab : A ⊆ B) (hz : Disjoint Z B) :
    Tendsto (fun n => Partition.info (Pinned.profile (planeBoxLaw n) (planeBox n))
      Z A ((planeBox n \ Z) \ B)) atTop
      (𝓝 (Pinned.regionProfile (planeLaw ν) Z A + Pinned.regionProfile (planeLaw ν) Z B -
        Pinned.regionProfile (planeLaw ν) Z (B \ A))) :=
  Pinned.tendsto_info_exterior (planeBoxLaw_exteriorMixing ν) (planeBoxLaw_converges ν)
    tendsto_planeBox hab hz

end UniqueCFT
end
