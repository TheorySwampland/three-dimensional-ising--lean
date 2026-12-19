module

public import QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling.Definition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening

/-! # Independent velocities on two separated magnetic windows -/

@[expose] public section
noncomputable section

namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling

open Metric QFTInfra.Foundation
open scoped ContDiff

private theorem plateau {K : Set (Point 2)} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ f : Point 2 → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      Function.support f = thickening r K ∧
      ∀ x ∈ K, ∀ y, dist y x ≤ r / 2 → f y = 1 := by
  obtain ⟨f, hf, _, hs, h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_thickening isClosed_cthickening (cthickening_subset_thickening' hr (half_lt_self hr) K)
  have hc : HasCompactSupport f := .of_support_subset_isCompact (hK.cthickening (r := r))
    (hs.subset.trans (thickening_subset_cthickening _ _))
  exact ⟨f, hf, hc, hs, fun x hx y hy => (h₁ y).mp (mem_cthickening_of_dist_le y x _ K hx hy)⟩

/-- A single smooth compactly supported velocity realizes independently
prescribed constants on closed neighbourhoods of the two windows. -/
theorem two_velocities {A B : Set (Point 2)} (hA : IsCompact A) (hB : IsCompact B)
    (hd : Disjoint A B) (u v : ℝ) :
    ∃ (w : RealTest) (δ : ℝ), HasCompactSupport (w : Point 2 → ℝ) ∧ 0 < δ ∧
      (∀ x ∈ A, ∀ y, dist y x ≤ δ → w y = u) ∧
      (∀ x ∈ B, ∀ y, dist y x ≤ δ → w y = v) := by
  obtain ⟨r, hr, hdis⟩ := hd.exists_thickenings hA hB.isClosed
  obtain ⟨f, hf, hfc, hfs, hf₁⟩ := plateau hA hr
  obtain ⟨g, hg, hgc, hgs, hg₁⟩ := plateau hB hr
  rw [← hfs, ← hgs] at hdis
  let w : Point 2 → ℝ := fun y => u * f y + v * g y
  have hc : HasCompactSupport w :=
    (hfc.mul_left (f := fun _ => u)).add (hgc.mul_left (f := fun _ => v))
  have hw : ContDiff ℝ ∞ w := (contDiff_const.mul hf).add (contDiff_const.mul hg)
  refine ⟨hc.toSchwartzMap hw, r / 2, hc, half_pos hr, ?_, ?_⟩
  · intro x hx y hy
    have hf' := hf₁ x hx y hy
    have hg' : g y = 0 :=
      Function.notMem_support.mp (Set.disjoint_left.mp hdis (show f y ≠ 0 by simp [hf']))
    change w y = u
    simp [w, hf', hg']
  · intro x hx y hy
    have hg' := hg₁ x hx y hy
    have hf' : f y = 0 :=
      Function.notMem_support.mp (Set.disjoint_left.mp hdis.symm (show g y ≠ 0 by simp [hg']))
    change w y = v
    simp [w, hf', hg']

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling
