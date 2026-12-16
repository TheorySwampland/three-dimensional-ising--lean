module

public import UniqueCFT.Conformal.Pressure.Cover
public import UniqueCFT.Entropy.Pulse.RemoteCut
public import UniqueCFT.Entropy.Pulse.Short.Buffer
public import UniqueCFT.Entropy.Contact.Transfer
import Mathlib.Tactic.Linarith

/-!
# Separated windows for translated rectangles

An exterior bound on the horizontal plane gives finite information
for a translated rectangle against the commutant of its buffered
enlargement. The enlargement stays on the positive side of the null
plane, so it is an admissible window for the pressure comparison.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra UniqueCFT.Modular.Inclusion Set
open Pulse Pulse.Short

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {Z : VonNeumannAlgebra H} {C x y ℓ t : ℝ}

theorem WindowBounds.translated {U : Set ℂ}
    (hb : Bornology.IsBounded U) (hp : ∀ z ∈ U, 0 < z.im) (c : ℝ) :
    ∃ M : ℝ, WindowBounds (tilt one_pos c '' develop U) M := by
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨M + |c|, ?_⟩
  have hl : M ≤ M + |c| := le_add_of_nonneg_right (abs_nonneg _)
  constructor <;> rintro _ ⟨p,hp',rfl⟩ <;> simp only [tilt_apply,one_mul,div_one]
  · exact hp _ (hp' (otherFoot_mem p))
  · exact (le_abs_self _).trans
      (((Complex.abs_im_le_norm (otherFoot p)).trans (hM _ (hp' (otherFoot_mem p)))).trans hl)
  · exact ((Complex.abs_re_le_norm (foot p)).trans (hM _ (hp' (foot_mem p)))).trans hl
  have hh : |p.2.2| ≤ M := (Complex.abs_im_le_norm (foot p)).trans (hM _ (hp' (foot_mem p)))
  linarith only [(abs_le.mp hh).1,neg_le_abs c]

theorem vertical_window (K : Kinematics G) (c : ℝ) {U : Set ℂ} (ho : IsOpen U) :
    Planar.represent (K.weyl.vertical c) (planeNet G.net U).commutant =
      (G.net.alg (tilt one_pos c '' develop U)).commutant := by
  have he : nullMove 0 0 c = tilt one_pos c := by
    funext p
    simp [nullMove,tilt_apply]
  change conjugate (K.weyl.vertical c) _ = _
  rw [planeNet_open _ ho,← conjugate_commutant,K.vertical_image _ _ (isOpen_develop ho),he]

theorem SeparatedWindow.of_rectangle (K : Kinematics G) (hΩ : ‖G.vacuum‖ = 1)
    (hl : Sweep.PlanarLocal (planeNet G.net)) (hb : Notch.Outer (planeNet G.net))
    (h : ExteriorBound G.vacuum (planeNet G.net) C) (c : ℝ)
    (hy : 0 < y) (hℓ : 0 < ℓ) (ht : 0 < t)
    (hz : Z ≤ (G.net.alg (tilt one_pos c '' develop (closure (lineBox x y ℓ t))ᶜ)).commutant) :
    SeparatedWindow G Z := by
  let d := y / 4
  have hd : 0 < d := by unfold d; linarith
  let U := lineBox (x-d-d-d) (y-d-d-d) (ℓ+2*d+2*d+2*d) (t+2*d+2*d+2*d)
  have ho : IsOpen U := isOpen_lineBox _ _ _ _
  have hp : ∀ z ∈ U, 0 < z.im := fun _ hz =>
    lt_trans (by unfold d; linarith : 0 < y-d-d-d) hz.2.2.1
  obtain ⟨M,hw⟩ := WindowBounds.translated (isBounded_lineBox _ _ _ _) hp c
  refine ⟨_,M,(tilt one_pos c).isOpenMap _ (isOpen_develop ho),hw,?_⟩
  have hi := (h.buffered hΩ hl hb x y hℓ ht hd).transport (K.weyl.vertical c) hΩ
  rw [K.vacuum_vertical,vertical_window K c ho,
    vertical_window K c isClosed_closure.isOpen_compl] at hi
  exact hi.mono hΩ le_rfl hz

end UniqueCFT.Entropy.Pressure
end
