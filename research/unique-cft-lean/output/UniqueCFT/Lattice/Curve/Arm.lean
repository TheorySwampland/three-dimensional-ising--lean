module

public import UniqueCFT.Lattice.Curve.Seam
public import UniqueCFT.Entropy.Curve.Lower
public import UniqueCFT.Entropy.Contact.Scale
import UniqueCFT.Lattice.Narrow.Separator
import UniqueCFT.Lattice.ContactTransfer.Margin

/-! The lattice contact uses an open disk, while the physical arms
exclude its closure. The average uses the same placement for both
arms, so a single null-set calculation reconciles the conventions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Metric MeasureTheory Set

variable {r N a b u v : ℝ}

theorem Windows.arm (r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Windows (ball 0 r) (leftArm r u) (rightArm r v) :=
  ⟨isOpen_ball,(isOpen_tube _ _ _).sdiff isClosed_closedBall,
    (isOpen_tube _ _ _).sdiff isClosed_closedBall,isBounded_ball,
    (window_openWing _ _ _).bounded,(window_openWing _ _ _).bounded,
    disjoint_left.mpr fun _ he hn => hn.2 (ball_subset_closedBall he),
    disjoint_left.mpr fun _ he hn => hn.2 (ball_subset_closedBall he),
    left_right_disjoint r hu hv⟩

theorem magnify_disk (hN : 0 < N) (r : ℝ) :
    magnify N (ball 0 r) = ball 0 (N*r) := by
  ext z
  rw [ContactTransfer.mem_magnify_iff hN,ContactTransfer.mem_disk_iff hN]

theorem magnify_arm (hN : 0 < N) (r a b : ℝ) :
    magnify N (openWing r a b) = openWing (N*r) (N*a) (N*b) := by
  rw [← preimage_scale_openWing hN r a b,magnify]
  exact image_preimage_eq _ fun z => ⟨_,smul_inv_smul₀ hN.ne' z⟩

theorem ae_wing (r a b : ℝ) : openWing r a b =ᵐ[volume] wing r a b := by
  apply ae_of_cover (openWing_subset_wing _ _ _)
  apply (Narrow.CurveCover.sphere 0 r).mono
  intro z hz
  have hm : z ∈ closedBall 0 r := by_contra fun h => hz.2 ⟨hz.1.1,h⟩
  exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hm) (not_lt.mp hz.1.2))

theorem reading_arm (S : Finset Site → ℝ) (hN : 0 < N) (r u v : ℝ) :
    reading S N (ball 0 r) (leftArm r u) (rightArm r v) = contact S (N*r) (N*u) (N*v) := by
  unfold leftArm rightArm
  rw [← (sample_eq S hN (window_ball 0 r) (window_openWing r (-u) 0)
    (window_openWing r 0 v)).2,contact_eq_integral]
  apply integral_congr_ae
  filter_upwards [sites_ae_eq (window_openWing _ _ _) (window_wing _ _ _)
      (ae_wing (N*r) (-(N*u)) 0),
    sites_ae_eq (window_openWing _ _ _) (window_wing _ _ _)
      (ae_wing (N*r) 0 (N*v))] with ω h₁ h₂
  simp only [sample,sampleContact,magnify_disk hN,magnify_arm hN,mul_neg,mul_zero,h₁,h₂]

end UniqueCFT.Entropy.Sweep.Curve
end
