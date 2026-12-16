module

public import UniqueCFT.Geometry.Pulse.DevelopAlgebra
public import UniqueCFT.Entropy.Pulse.Net

/-! Local removal of one circular seam. Testing a bounded neighborhood
at a time also handles unbounded windows and successive removals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Sweep Set Metric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {R : ℝ} {c z : ℂ} {A : Set ℂ} {T : VonNeumannAlgebra H}

theorem circle_removal (h : CircleCover (planeNet N) R)
    (ho : IsOpen A) (ht : ∀ y ∈ A, y ∉ sphere c R → plane y ∈ N.localRegion T)
    (hz : z ∈ A) : plane z ∈ N.localRegion T := by
  obtain ⟨r,hr,hz'⟩ := Metric.isOpen_iff.mp ho z hz
  have hb : plane z ∈ develop (ball z r) := by
    change z ∈ plane ⁻¹' develop (ball z r)
    rw [plane_develop]
    exact mem_ball_self hr
  refine ⟨_,isOpen_develop isOpen_ball,hb,?_⟩
  rw [← planeNet_open N isOpen_ball]
  refine h _ isOpen_ball isBounded_ball c T ?_
  rintro y ⟨hy,he⟩
  obtain ⟨d,hd,hw⟩ := exists_small_develop (N.isOpen_localRegion _) (ht y (hz' hy) he)
  obtain ⟨u,hu,hb'⟩ := Metric.isOpen_iff.mp isOpen_ball y hy
  refine ⟨min d u, lt_min hd hu, (ball_subset_ball (min_le_right _ _)).trans hb',?_⟩
  rw [planeNet_open N isOpen_ball]
  exact (N.mono ((develop_mono (ball_subset_ball (min_le_left _ _))).trans hw)).trans
    (N.localRegion_le _)

theorem two_circle_removal (h : CircleCover (planeNet N) R) {d : ℂ}
    (ho : IsOpen A) (ht : ∀ y ∈ A, y ∉ sphere c R → y ∉ sphere d R →
      plane y ∈ N.localRegion T)
    (hz : z ∈ A) : plane z ∈ N.localRegion T :=
  circle_removal h ho (fun y hy hc =>
    circle_removal h (ho.sdiff isClosed_sphere)
      (fun w hw => ht w hw.1 hw.2) (show y ∈ A \ sphere c R from ⟨hy,hc⟩)) hz

end UniqueCFT.Entropy.Pulse
end
