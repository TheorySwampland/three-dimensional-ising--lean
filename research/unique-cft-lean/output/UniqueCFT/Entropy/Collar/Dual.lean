module

public import UniqueCFT.Entropy.Collar.Exterior
public import UniqueCFT.Entropy.Pulse.Platform
public import UniqueCFT.Entropy.WordMotion

/-! The charge of two wings with the guards already present is
bounded by a straight contact across the outer disk. Only the
conditioning region requires exact duality. The other side of the
comparison uses local windows and the vacuum dual inequality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Entropy Entropy.Sweep Entropy.PulseWord.Algebra Wedge Metric Set Filter
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {s r t η c : ℝ}

namespace Valid

variable (h : Valid s r t η)
include h

theorem inset : Curve.Inset (base s r t η) 0 := by
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with k hk z hz
  rw [smul_zero,sub_zero]
  exact h.contract hk hz

theorem windows : Curve.Windows (base s r t η) (openWing s r t η false)
    (openWing s r t η true) := by
  refine ⟨h.base_open,h.wing_open _,h.wing_open _,isBounded_ball.subset h.base_ball,
    isBounded_ball.subset (fun _ hz => hz.1),isBounded_ball.subset (fun _ hz => hz.1),
    disjoint_left.mpr (fun _ hb hw => (openWing_subset _ hw).2.1 hb),
    disjoint_left.mpr (fun _ hb hw => (openWing_subset _ hw).2.1 hb),?_⟩
  exact wings.symm.mono (openWing_subset _) (openWing_subset _)

end Valid

namespace Thin

variable (h : Thin s r t η c)
include h

theorem charge_le (v : Vacuum Ω) (hm : PlanarLocal M) (hf : PlanarFractional Ω M)
    (hl : Isolated.OpenLimit M) (hc : ∀ q, CircleCover M q)
    (hx : Curve.Exact M (base s r t η))
    (ht : (spatialGain Ω).test (M (openWing s r t η true))) :
    Curve.charge Ω M (base s r t η) (openWing s r t η false) (openWing s r t η true) ≤
      cutContact Ω M 1 0 (length s r η) (length s r η) := by
  obtain ⟨u,hu,hd⟩ := flip_motion hf h.pos h.shift
  let B := base s r t η
  let U := openWing s r t η false
  let V := openWing s r t η true
  let D := M (ball 0 1)
  let L := M (leftArm 1 (length s r η))
  let X := conjugate u (M V)
  have w := h.windows
  have hU : conjugate u (M U) ≤ L := by
    rw [hd U w.left w.left_bound (h.regular false)]
    exact hm.isotone h.inverted_left
  have hV : X ≤ M (rightArm 1 (length s r η)) := by
    unfold X
    rw [hd V w.right w.right_bound (h.regular true)]
    exact hm.isotone h.inverted_right
  have ht' : (spatialGain Ω).test X := by
    simpa only [hu] using spatial_test_conjugate u ht
  have ha : Apart (join D L) X := by
    have ha' := hm.locality (disjoint_disk_right 1 0 (length s r η))
    rw [diskAt_zero,rightAt_zero] at ha'
    exact (ha'.join_left (hm.locality (left_right_disjoint 1 h.length_pos.le
      h.length_pos.le))).mono le_rfl hV
  have h₁ : cap (join D L) X ≤ conjugate u (M B) := by
    have hp : conjugate u (M (closure B)ᶜ) ≤ join (join D L) X := by
      rw [conjugate_le]
      apply exterior_cover hm.isotone hl (hc r) w.right w.left (fun _ => h.outside_open)
      · rw [← conjugate_le]
        exact le_join_right _ _
      · rw [← conjugate_le]
        exact hU.trans ((le_join_right _ _).trans (le_join_left _ _))
      intro z d _ hz
      have hy : ∀ y ∈ closure (ball z d), r < ‖y‖ := fun y hy => by
        simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using
          (hz (closure_ball_subset_closedBall hy))
      rw [← conjugate_le,hd _ isOpen_ball isBounded_ball
        (fun y h' => flip_regular h.pos h.shift (hy y h').le)]
      apply le_trans _ ((le_join_left D L).trans (le_join_left _ _))
      apply hm.isotone
      rintro _ ⟨y,h',rfl⟩
      exact flip_disk h.pos h.shift (hy y (subset_closure h'))
    have he := anti hp
    rw [conjugate_commutant] at he
    exact he.trans (conjugate_mono u hx)
  have h₂ : conjugate u (join (M B) (M U)) ≤ cap D X := by
    have hd' : Apart (conjugate u (M B)) D :=
      (flipped_disk hm (hc 1) h.pos h.shift hd).mono (conjugate_mono u
        (hm.isotone h.base_ball)) le_rfl
    have hu' : Apart (conjugate u (M U)) D :=
      (flipped_disk hm (hc 1) h.pos h.shift hd).mono (conjugate_mono u
        (hm.isotone (show U ⊆ ball (0:ℂ) r from fun _ h' => h'.1))) le_rfl
    have hv : Apart (conjugate u (join (M B) (M U))) X :=
      ((hm.locality w.base_right).join_left (hm.locality w.gap)).conjugate u
    rw [conjugate_join] at hv ⊢
    exact (hd'.join_left hu').join_right hv
  have he : chargeAt Ω (conjugate u (M B)) (conjugate u (join (M B) (M U))) X =
      Curve.charge Ω M B U V := by
    simpa only [hu,X,Curve.charge] using chargeAt_conjugate u v.unit (M B) (join (M B) (M U)) (M V)
  rw [← he,cutContact,diskAt_zero,leftAt_zero,rightAt_zero]
  exact (chargeAt_le_of_interval v.unit h₁ h₂ ((cap_apart D X).mono
    ((conjugate_mono u (le_join_left _ _)).trans h₂) le_rfl) (cap_apart D X)).trans
    ((v.dual (le_join_left D L) ha ht').trans (chargeAt_mono _ _ _ hV))

end Thin
end UniqueCFT.Geometry.Collar.Band
end
