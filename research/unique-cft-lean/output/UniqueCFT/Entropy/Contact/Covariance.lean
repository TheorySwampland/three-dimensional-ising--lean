module

public import UniqueCFT.Entropy.Contact.Arm
public import UniqueCFT.Entropy.Contact.Motion
import Mathlib.Tactic.Linarith

/-! Changes of planar frame on bounded open windows. Each frame is
implemented by one vacuum-preserving unitary acting on all windows.
No continuity in the frame parameter is required for a fixed cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Geometry.Wedge PulseWord.Algebra Metric Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M N : Set ℂ → VonNeumannAlgebra H} {f : ℂ → ℂ}

def PlanarMap (Ω : H) (M N : Set ℂ → VonNeumannAlgebra H) (f : ℂ → ℂ) : Prop :=
  ∃ u : Motion H, u Ω = Ω ∧ ∀ A : Set ℂ, IsOpen A → Bornology.IsBounded A →
    N (f ⁻¹' A) = conjugate u (M A)

/-- Covariance under all rigid changes of orientation and origin. -/
def PlanarRigid (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ (a : Circle) (v : ℂ), PlanarMap Ω M M (fun z => rotation a z - v)

theorem PlanarRigid.rotate (h : PlanarRigid Ω M) (a : Circle) :
    PlanarMap Ω M M (rotation a) := by
  simpa only [sub_zero] using h a 0

theorem PlanarRigid.translate (h : PlanarRigid Ω M) (x : ℝ) :
    PlanarMap Ω M M (fun z => z + (x : ℂ)) := by
  simpa only [rotation_apply,Circle.coe_one,one_mul,sub_neg_eq_add] using h 1 (-(x : ℂ))

theorem window_leftAt (r x u : ℝ) : Window (leftAt r x u) :=
  (window_tube _ _ _).sdiff ⟨measurableSet_closedBall,isBounded_closedBall⟩

theorem window_rightAt (r x v : ℝ) : Window (rightAt r x v) :=
  (window_tube _ _ _).sdiff ⟨measurableSet_closedBall,isBounded_closedBall⟩

theorem PlanarMap.cut (h : PlanarMap Ω M N f) (hΩ : ‖Ω‖ = 1)
    {r x u v s y a b : ℝ}
    (hd : f ⁻¹' diskAt r x = diskAt s y)
    (hl : f ⁻¹' leftAt r x u = leftAt s y a)
    (hr : f ⁻¹' rightAt r x v = rightAt s y b) :
    cutContact Ω M r x u v = cutContact Ω N s y a b := by
  obtain ⟨w,hw,hm⟩ := h
  rw [cutContact,cutContact,← hd,← hl,← hr,
    hm (diskAt r x) isOpen_ball isBounded_ball,
    hm _ (isOpen_leftAt _ _ _) (window_leftAt _ _ _).bounded,
    hm _ (isOpen_rightAt _ _ _) (window_rightAt _ _ _).bounded,← conjugate_join]
  symm
  simpa only [hw] using chargeAt_conjugate w hΩ (M (diskAt r x))
      (join (M (diskAt r x)) (M (leftAt r x u))) (M (rightAt r x v))

theorem preimage_translate_tube (r x a b : ℝ) :
    (fun z => z + (x : ℂ)) ⁻¹' tube r (x+a) (x+b) = tube r a b := by
  ext z
  simp only [mem_preimage,mem_tube,Complex.add_im,Complex.ofReal_im,add_zero,
    Complex.add_re,Complex.ofReal_re]
  exact and_congr_right fun _ => and_congr (by constructor <;> intro <;> linarith)
    (by constructor <;> intro <;> linarith)

theorem PlanarRigid.cut_translate (h : PlanarRigid Ω M) (hΩ : ‖Ω‖ = 1) (r x u v : ℝ) :
    cutContact Ω M r x u v = cutContact Ω M r 0 u v := by
  have hb : (fun z => z + (x : ℂ)) ⁻¹' closedBall (x : ℂ) r = closedBall 0 r := by
    ext z
    simp only [mem_preimage,mem_closedBall,dist_eq_norm,add_sub_cancel_right,sub_zero]
  apply (h.translate x).cut hΩ
  · ext z
    simp only [diskAt,mem_preimage,mem_ball,dist_eq_norm,add_sub_cancel_right,Complex.ofReal_zero,
      sub_zero]
  · rw [leftAt,preimage_sdiff,hb,leftAt_zero,leftArm,openWing]
    exact congrArg (fun A => A \ closedBall 0 r) (by
      simpa only [add_zero,← sub_eq_add_neg] using preimage_translate_tube r x (-u) 0)
  · rw [rightAt,preimage_sdiff,hb,rightAt_zero,rightArm,openWing]
    exact congrArg (fun A => A \ closedBall 0 r) (by
      simpa only [add_zero] using preimage_translate_tube r x 0 v)

end UniqueCFT.Entropy.Sweep
end
