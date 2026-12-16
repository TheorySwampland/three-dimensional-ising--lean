module

public import UniqueCFT.Lattice.Pinned.DiskLayer
public import UniqueCFT.Lattice.PlaneShellProduct
public import UniqueCFT.Lattice.PlanePinBridge
public import UniqueCFT.Entropy.Mutual.Plane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Product domination for two regions separated by a circular annulus.

For a gap of width `w` use shell parameter `w / 16`. The logarithmic
cost of the two shells is at most a constant times `1 + R / w`. The
constant is independent of the size of the Gibbs box and of all prior
spin records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Partition
open Entropy.Sweep PlaneShell QFTModel.Ising3D

def PlaneDiskDomination (C d₀ : ℝ) : Prop :=
  ∀ (n : ℕ) (ω : Circle × ℂ) (R w : ℝ), 0 < R → d₀ ≤ w →
    ∀ {Z P Q : Finset PlaneSite} (hz : Z ⊆ planeBox n),
      P ⊆ planeBox n \ Z → Q ⊆ planeBox n \ Z → ∀ hd : Disjoint P Q,
        (∀ i ∈ P, ‖position ω i‖ ≤ R) →
        (∀ i ∈ Q, R + w ≤ ‖position ω i‖) → ∀ p : Pattern Z,
          Mutual.ProductBound (Mutual.finiteJoint (planePinnedLaw hz p) (planeBox n \ Z) hd)
            (Real.exp (C * (1 + R / w)))

theorem exists_planeDiskDomination (ν : CriticalState) :
    ∃ C d₀ : ℝ, 0 < C ∧ 0 < d₀ ∧ PlaneDiskDomination C d₀ := by
  obtain ⟨b, C, hb, hC, hcov⟩ := exists_disk_cover ν
  refine ⟨64 * C, 16 * b, by positivity, by linarith only [hb], ?_⟩
  intro n ω R w hR hw Z P Q hz hp hq hd hP hQ p
  have hw' : 0 < w := by linarith only [hb, hw]
  have hba : b ≤ w / 16 := by linarith only [hw]
  let G := disk ω R (w / 16) hR.le (hb.trans hba)
  have hc : G.Cover n C := hcov n ω R (w / 16) hR.le hba
  have hP' (i) (hi : i ∈ P) : G.level (planeEmbed i) ≤ G.a := by
    change diskR ω R (planeEmbed i) ≤ w / 16
    rw [diskR_plane]
    linarith only [hw', hP i hi]
  have hQ' (i) (hi : i ∈ Q) : 15 * G.a ≤ G.level (planeEmbed i) := by
    change 15 * (w / 16) ≤ diskR ω R (planeEmbed i)
    rw [diskR_plane]
    linarith only [hw', hQ i hi]
  apply (G.productBound hc hz hp hq hd hP' hQ' p).mono
  rw [Real.exp_le_exp]
  change 2 * C * (1 + 2 * R / (w / 16)) ≤ _
  have he : 2 * R / (w / 16) = 32 * (R / w) := by field_simp; norm_num
  rw [he]
  linarith only [hC]

theorem PlaneDiskDomination.pinned {C d₀ : ℝ} (h : PlaneDiskDomination C d₀)
    {n : ℕ} (ω : Circle × ℂ) (R w : ℝ) (hR : 0 < R) (hw : d₀ ≤ w)
    {Z P Q : Finset PlaneSite} (hz : Z ⊆ planeBox n)
    (hp : P ⊆ planeBox n \ Z) (hq : Q ⊆ planeBox n \ Z) (hd : Disjoint P Q)
    (hP : ∀ i ∈ P, ‖position ω i‖ ≤ R) (hQ : ∀ i ∈ Q, R + w ≤ ‖position ω i‖)
    (p : Pattern Z) :
    cmi (finiteEntropy (planePinnedLaw hz p) (planeBox n \ Z)) P ∅ Q ≤ C * (1 + R / w) := by
  have hh := Mutual.cmi_finiteEntropy_le_log _ _ hd (Finset.union_subset hp hq)
    (h n ω R w hR hw hz hp hq hd hP hQ p)
  rwa [Real.log_exp] at hh

end UniqueCFT
end
