module

public import UniqueCFT.Lattice.Collar.Large
public import UniqueCFT.Model.Loop.Fill
public import UniqueCFT.Model.Loop.Group

/-! Exact duality holds for the large envelopes and the disk with
either or both of them adjoined. A partial contact with smaller
wings is obtained by the usual two-sided subcontact theorem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Metric Filter Geometry.Collar.Band Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α r x u ξ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} (h : FixedArmLimit hμ hR α t)

include h

theorem large_side_exact (hr : 0 < r) (hξ : 0 < ξ) (i : Bool) :
    Curve.Exact (planeNet (completedGround hμ hR).net)
      (ball 0 r ∪ large r x u ξ i) := by
  apply GNS.exact_fill hμ hR (isOpen_ball.union (large_open _ _ _ _ _))
    (isOpen_ball.union (largeCap_open r x u ξ i)) (union_subset_union Subset.rfl sdiff_subset)
  · refine h.exact_inset (c := 0) (isOpen_ball.union (largeCap_open _ _ _ _ _))
      (isBounded_ball.union (largeCap_bounded _ _ _ _ _)) ⟨0,.inl (mem_ball_self hr)⟩ ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with k hk z hz
    rw [smul_zero,sub_zero]
    rw [closure_union] at hz
    exact hz.imp (large_disk_shrink hr hk z) (largeCap_shrink hr hξ hk z)
  apply (Narrow.CurveCover.sphere 0 r).mono
  rintro z ⟨(hz|hz),hn⟩
  · exact (hn (.inl hz)).elim
  have hm : z ∈ closedBall (0:ℂ) r := by_contra fun hu => hn (.inr ⟨hz,hu⟩)
  exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hm)
    (le_of_not_gt fun hl => hn (.inl (mem_ball.mpr hl))))

theorem large_exact (hr : 0 < r) (hξ : 0 < ξ) :
    Curve.ExactUnions (planeNet (completedGround hμ hR).net)
      (ball 0 r) (large r x u ξ false) (large r x u ξ true) := by
  refine ⟨h.exact_inset isOpen_ball isBounded_ball (nonempty_ball.mpr hr)
    (Curve.Inset.disk hr),h.large_side_exact hr hξ false,h.large_side_exact hr hξ true,?_⟩
  apply GNS.exact_fill hμ hR ((isOpen_ball.union (large_open _ _ _ _ _)).union (large_open _ _ _ _ _))
    (largeHull_open r x u ξ)
    (union_subset_union (union_subset_union Subset.rfl sdiff_subset) sdiff_subset) _
    (large_seam _ _ _ _).symm.small
  refine h.exact_inset (c := 0) (largeHull_open _ _ _ _) (largeHull_bounded _ _ _ _)
    ⟨0,.inl (.inl (mem_ball_self hr))⟩ ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with k hk z hz
  rw [smul_zero,sub_zero]
  exact large_shrink hr hξ hk z hz

end UniqueCFT.FixedArmLimit
end
