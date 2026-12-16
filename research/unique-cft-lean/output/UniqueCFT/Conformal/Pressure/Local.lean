module

public import UniqueCFT.Conformal.Modular.Inclusion.Profile
public import UniqueCFT.Entropy.Pressure.Translation
public import UniqueCFT.Entropy.Pulse.Antiunitary
public import UniqueCFT.Entropy.Pulse.Density
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# A density bound on the opposite null cut

Modular reflection reverses both the sign of a cut and its orientation.
This turns the finite-detector mixed comparison into the comparison
for growing exterior wedges. The short translations are the physical
Weyl motions and preserve the vacuum.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra UniqueCFT.Modular.Inclusion Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P X Y : VonNeumannAlgebra H} {w f b B g : Profile} {δ s : ℝ}

def oppositeCut (N : Net H) (f : Profile) := N.alg (opposite f)

theorem oppositeCut_mono (N : Net H) : Monotone (oppositeCut N) := by
  intro f g hfg
  exact N.mono (preimage_mono (region_anti (neg_le_neg hfg)))

def MixedCut (G : Ground H) : Prop :=
  ∀ {X : VonNeumannAlgebra H} {w f h : Profile}, Allowed w → Direction f → Direction h →
    Apart (G.net.cut w) X →
    chargeAt G.vacuum (G.net.cut (w+h+f)) (G.net.cut (w+h)) X ≤
      chargeAt G.vacuum (G.net.cut (w+f)) (G.net.cut w) X

theorem apart_reflected (J : Conjugation H) (h : Apart P X) :
    Apart (J.image P) (J.image X) := by
  intro a ha
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro b hb
  have he := VonNeumannAlgebra.mem_commutant_iff.mp (h (J.mem_image.mp ha)) _ (J.mem_image.mp hb)
  simpa only [Conjugation.push_twice] using J.push_commute he

variable (K : Kinematics G) (hΩ : ‖G.vacuum‖ = 1)

include K in
theorem reflected_cut (f : Profile) :
    (mirror G.base).image (G.net.cut (-f)) = oppositeCut G.net f :=
  K.mirror_image _ (isOpen_region _)

include K hΩ in
theorem reflected_charge (b g : Profile) (X : VonNeumannAlgebra H) :
    chargeAt G.vacuum (G.net.cut (-b)) (G.net.cut (-g)) ((mirror G.base).image X) =
      chargeAt G.vacuum (oppositeCut G.net b) (oppositeCut G.net g) X := by
  have hv : (mirror G.base).act G.vacuum = G.vacuum :=
    UniqueCFT.Modular.modularConjugation_vacuum G.base.1 G.base.2
  rw [← (mirror G.base).charge_eq hΩ, hv, reflected_cut K, reflected_cut K,
    Conjugation.image_twice]

include K hΩ in
theorem outward_mixed (h : MixedCut G) (hw : Allowed (-(w+g+f)))
    (hf : Direction f) (hg : Direction g) (ha : Apart (oppositeCut G.net (w+g+f)) X) :
    stepCost G.vacuum (oppositeCut G.net) X w f ≤
      stepCost G.vacuum (oppositeCut G.net) X (w+g) f := by
  have hp := apart_reflected (mirror G.base) ha
  rw [← reflected_cut K (w+g+f), Conjugation.image_twice] at hp
  have he := h hw hf hg hp
  rw [show -(w+g+f)+g+f = -w by abel,
    show -(w+g+f)+g = -(w+f) by abel,
    show -(w+g+f)+f = -(w+g) by abel, reflected_charge K hΩ, reflected_charge K hΩ] at he
  exact he

include K hΩ in
theorem opposite_cost_of_mixed (h : MixedCut G) :
    IncreasingCost G.vacuum (oppositeCut G.net) where
  mono := oppositeCut_mono _
  mixed {X b g f} hb hg hf hbg hp := by
    have hd : Direction (g-b) := by
      obtain ⟨A,hA⟩ := hg.bounded
      exact ⟨sub_nonneg.mpr hbg, hg.continuous.sub hb.continuous,
        A, fun x => (sub_le_self _ (hb.nonneg x)).trans (hA x)⟩
    have hw : Allowed (-(g+f)) := by
      obtain ⟨A,hA⟩ := (hg.add hf).bounded
      exact Allowed.bounded (k := -A) (M := 0) fun x =>
        ⟨neg_le_neg (hA x), neg_nonpos.mpr ((hg.add hf).nonneg x)⟩
    have he : b + (g-b) = g := by abel
    have hm := outward_mixed K hΩ h (w := b) (by rwa [he]) hf hd (by rwa [he] )
    rwa [he] at hm

private theorem reflect_weyl (t : ℝ) (p : Point) :
    reflect (weylMove (-t) 0 p) = weylMove (-t) 0 (reflect p) := by
  simp [reflect, weylMove, nullMove]

theorem translate_opposite (t : ℝ) (f : Profile) :
    weylMove (-t) 0 '' opposite f = opposite (translateProfile f t) := by
  have he : translate t (-f) = -translateProfile f t := by
    funext x
    simp only [translate, translateProfile, Pi.neg_apply, add_comm t x]
  rw [opposite, opposite, ← he, ← translate_region]
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨reflect q, hq, (reflect_weyl _ _).symm⟩
  · rintro ⟨q,hq,heq⟩
    refine ⟨reflect q, ?_, ?_⟩
    · simpa [reflect] using (show q ∈ region (-f) from hq)
    · rw [← reflect_weyl, heq]
      simp [reflect]

include K in
theorem horizontal_opposite (t : ℝ) (f : Profile) :
    conjugate (K.weyl.op (-t) 0) (oppositeCut G.net f) = oppositeCut G.net (translateProfile f t) := by
  rw [oppositeCut, K.weyl_image _ _ _ (isOpen_opposite _), translate_opposite]
  rfl

theorem opposite_window (hd : 0 < δ) (hb : Direction b) (hB : Direction B)
    (hx : X ≤ Y) (hy : Approximable Y) (ha : Apart (oppositeCut G.net (B+B)) Y)
    (hs : ∀ t ∈ Icc 0 δ, translateProfile b t ≤ B)
    (ht : ∀ t ∈ Icc 0 δ, conjugate (K.weyl.op (-t) 0) X ≤ Y) :
    ShiftWindow G.vacuum (oppositeCut G.net) X Y b B δ :=
  ⟨hd,hb,hB,hx,hy,ha,hs,fun t h => ⟨_,K.vacuum_weyl _ _,ht t h,
    fun g _ => horizontal_opposite K t g⟩⟩

include K in
theorem opposite_local_density (v : Vacuum G.vacuum) (h : MixedCut G)
    (hd : 0 < δ) (hb : Direction b) (hB : Direction B)
    (hx : X ≤ Y) (hy : Approximable Y) (ha : Apart (oppositeCut G.net (B+B)) Y)
    (hs : ∀ t ∈ Icc 0 δ, translateProfile b t ≤ B)
    (ht : ∀ t ∈ Icc 0 δ, conjugate (K.weyl.op (-t) 0) X ≤ Y)
    (hf : Direction f) (hc : HasCompactSupport f) (hle : f ≤ b)
    (hs' : 0 < s) (hl : ∀ x t, t ∈ Icc 0 δ → f (x+t) ≠ 0 → s ≤ B x)
    (hD : stepCost G.vacuum (oppositeCut G.net) Y B B ≠ ⊤) :
    chargeAt G.vacuum (oppositeCut G.net 0) (oppositeCut G.net f) X ≤
      ENNReal.ofReal (2 * (stepCost G.vacuum (oppositeCut G.net) Y B B).toReal /
        (δ*s) * ∫ x, f x) :=
  (opposite_window K hd hb hB hx hy ha hs ht).density
    (opposite_cost_of_mixed K v.unit h) v hf hc hle hs' hl hD

end UniqueCFT.Entropy.Pressure
end
