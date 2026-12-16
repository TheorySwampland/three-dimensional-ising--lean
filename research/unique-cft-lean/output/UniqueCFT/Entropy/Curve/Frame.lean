module

public import UniqueCFT.Entropy.Curve.Conserve
public import UniqueCFT.Entropy.SweepMean

/-! Rigid changes of frame for a complete contact and its subwindows.
The frame may be chosen after the limiting disk radius is fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Geometry.Wedge Set Metric
open Geometry (planeReading planeReading_eq)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ} {S : Finset Site → ℝ}
    {A B U V : Set ℂ} {k : ℝ}

def frame (θ : Circle) (d : ℂ) (z : ℂ) := rotation θ z - d

theorem frame_isometry (θ : Circle) (d : ℂ) : Isometry (frame θ d) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [frame,frame,dist_sub_right,(rotation θ).isometry.dist_eq]

theorem frame_disk (θ : Circle) (d : ℂ) (r : ℝ) :
    frame θ d ⁻¹' ball 0 r = ball ((rotation θ).symm d) r := by
  simpa only [frame,LinearIsometryEquiv.apply_symm_apply,sub_self] using
    (frame_isometry θ d).preimage_ball ((rotation θ).symm d) r

theorem frame_window (θ : Circle) (d : ℂ) (ha : Window A) : Window (frame θ d ⁻¹' A) :=
  ⟨ha.measurable.preimage (frame_isometry θ d).continuous.measurable,
    (frame_isometry θ d).antilipschitzWith.isBounded_preimage ha.bounded⟩

theorem Windows.frame (hw : Windows B U V) (θ : Circle) (d : ℂ) :
    Windows (Curve.frame θ d ⁻¹' B) (Curve.frame θ d ⁻¹' U) (Curve.frame θ d ⁻¹' V) := by
  have hi := frame_isometry θ d
  exact ⟨hw.base.preimage hi.continuous,hw.left.preimage hi.continuous,
    hw.right.preimage hi.continuous,hi.antilipschitzWith.isBounded_preimage hw.base_bound,
    hi.antilipschitzWith.isBounded_preimage hw.left_bound,
    hi.antilipschitzWith.isBounded_preimage hw.right_bound,
    hw.base_left.preimage _,hw.base_right.preimage _,hw.gap.preimage _⟩

theorem frame_plane (hs : TranslationInvariant S) (hk : 0 < k) (θ : Circle) (d : ℂ)
    (ha : Window A) :
    planeReading S (magnify k (frame θ d ⁻¹' A)) = planeReading S (magnify k A) := by
  have h₁ := ha.magnify hk
  have h₂ := (frame_window θ d ha).magnify hk
  rw [planeReading_eq h₂,planeReading_eq h₁]
  apply average_rigid hs h₁ h₂ (-(k • d)) θ
  intro z
  obtain ⟨w,rfl⟩ : ∃ w : ℂ, k • w = z := ⟨_,smul_inv_smul₀ hk.ne' z⟩
  rw [map_smul,add_comm,← sub_eq_add_neg,← smul_sub]
  have hi : Function.Injective (fun z : ℂ => k • z) := smul_right_injective ℂ hk.ne'
  unfold magnify
  rw [hi.mem_set_image,hi.mem_set_image]
  rfl

theorem reading_frame (hs : TranslationInvariant S) (hk : 0 < k) (θ : Circle) (d : ℂ)
    (hb : Window B) (hu : Window U) (hv : Window V) :
    reading S k (frame θ d ⁻¹' B) (frame θ d ⁻¹' U) (frame θ d ⁻¹' V) = reading S k B U V := by
  have he (A C : Set ℂ) : magnify k A ∪ magnify k C = magnify k (A ∪ C) :=
    (image_union _ _ _).symm
  simp only [reading,Geometry.conditional,he,← preimage_union,
    frame_plane hs hk θ d (hb.union hu),frame_plane hs hk θ d (hb.union hv),
    frame_plane hs hk θ d hb,frame_plane hs hk θ d ((hb.union hu).union hv)]

theorem charge_frame (hΩ : ‖Ω‖ = 1) (hr : PlanarRigid Ω M) (θ : Circle) (d : ℂ)
    (hw : Windows B U V) :
    charge Ω M (frame θ d ⁻¹' B) (frame θ d ⁻¹' U) (frame θ d ⁻¹' V) = charge Ω M B U V := by
  obtain ⟨w,hw',hm⟩ := hr θ d
  unfold frame charge
  rw [hm _ hw.base hw.base_bound,hm _ hw.left hw.left_bound,hm _ hw.right hw.right_bound,
    ← conjugate_join]
  simpa only [hw'] using chargeAt_conjugate w hΩ (M B) (join (M B) (M U)) (M V)

theorem Transfers.frame (h : Transfers S N Ω M B U V) (hs : TranslationInvariant S)
    (hN : ∀ n, 0 < N n) (hΩ : ‖Ω‖ = 1) (hr : PlanarRigid Ω M)
    (hw : Windows B U V) (θ : Circle) (d : ℂ) :
    Transfers S N Ω M (Curve.frame θ d ⁻¹' B) (Curve.frame θ d ⁻¹' U) (Curve.frame θ d ⁻¹' V) :=
  h.converges.congr (.of_forall fun n => (reading_frame hs (hN n) θ d
    hw.base_window hw.left_window hw.right_window).symm) (charge_frame hΩ hr θ d hw).symm

end UniqueCFT.Entropy.Sweep.Curve
end
