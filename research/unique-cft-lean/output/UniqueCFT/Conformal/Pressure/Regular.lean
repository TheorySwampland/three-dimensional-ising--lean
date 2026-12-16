module

public import UniqueCFT.Conformal.Pressure.Cost.Energy
public import UniqueCFT.Conformal.Pressure.Successive
public import UniqueCFT.Entropy.Pressure.Bracket
public import UniqueCFT.Entropy.Pressure.Family
public import UniqueCFT.Entropy.WordConvex

/-!
# Pressure for concrete finite detectors

The positive-energy direction is realized by the modular inclusion of the
ordinary cut. The main theorem uses the two chord bounds on successive
copies of one interval. It only requires the kinematic cut data, a
normalized vacuum and a finite detector commuting with the outer cut.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {f g h w : Profile} {X F : VonNeumannAlgebra H}

theorem Direction.allowed_neg (hf : Direction f) : Allowed (-f) := by
  obtain ⟨A,hA⟩ := hf.bounded
  exact Allowed.bounded (k := -A) (M := 0)
    (fun x => ⟨neg_le_neg (hA x), neg_nonpos.mpr (hf.nonneg x)⟩)

theorem regular_of_detector {n : ℕ} [NeZero n] (e : Chart F n)
    (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1)
    (hd : e.spectrum.Diagonal G.vacuum) (hw : Allowed w) (hp : Apart (G.net.cut w) F)
    (hv : variationAt e K w) : Regular (information G F w) :=
  regular_of_envelope (variation_of_detector e D hΩ hd hw hp hv)
    (fun hf hh => energy_add D hf hh)

variable (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1)

include D hΩ

theorem regular_information (hw : Allowed w) (hf : Factor F) (hp : Apart (G.net.cut w) F) :
    Regular (information G F w) := by
  have hm {x : Profile} (hx : Direction x) : Apart (G.net.cut (w+x)) F :=
    hp.mono (G.net.cut_anti (le_add_of_nonneg_right hx.nonneg)) le_rfl
  have ho : Ordered (information G F w) := by
    intro g h f hg hh hdir hgh
    obtain ⟨n, hn, ⟨e⟩⟩ := hf
    let _ : NeZero n := ⟨hn⟩
    obtain ⟨d,hd⟩ := Chart.exists_diagonal_chart G.vacuum e
    have a := half_profile D hΩ (hw.add hg.allowed) hdir
    have b := half_profile D hΩ (hw.add hh.allowed) hdir
    have hl : G.net.cut (w+h) ≤ conjugate (K.system.flow f 1) (G.net.cut (w+g)) := by
      rw [move_profile D hdir, one_smul, add_assoc]
      exact G.net.cut_anti (add_le_add_right hgh _)
    have he := a.successive_information d b hd (hm hg) hl
    simpa only [information, move_profile D hdir, one_smul, add_assoc] using he
  apply Mixed.regular
  apply Ordered.mixed ho
  · intro x y hx _ hxy
    exact hf.mutual_mono hΩ (G.net.cut_anti (add_le_add_right hxy w)) (hm hx).symm
  · intro x y hx hy
    have h := half_profile D hΩ (hw.add hx.allowed) hy
    apply (continuousOn_information hΩ hf (hm hx) h.half h.continuous).congr
    intro t _
    simp only [move_profile D hy, information, add_assoc]

theorem family_at_cut (hw : Allowed w) (hp : Apart (G.net.cut w) X) :
    Family G.vacuum (fun x => G.net.cut (w+x)) X where
  anti _ _ h := G.net.cut_anti (add_le_add_right h _)
  apart := by rwa [add_zero]
  detector _ hF hX := regular_information D hΩ hw hF (hp.mono le_rfl hX)

theorem family_at_zero (hp : Apart (G.net.cut 0) X) :
    Family G.vacuum G.net.cut X := by
  simpa only [zero_add] using family_at_cut D hΩ Allowed.zero hp

theorem profile_charge_mixed (hw : Allowed w) (hf : Direction f) (hh : Direction h)
    (hp : Apart (G.net.cut w) X) :
    chargeAt G.vacuum (G.net.cut (w+h+f)) (G.net.cut (w+h)) X ≤
      chargeAt G.vacuum (G.net.cut (w+f)) (G.net.cut w) X := by
  apply chargeAt_le_of_mixed
  intro F hF hX
  have hr := regular_information D hΩ hw hF (hp.mono le_rfl hX)
  simpa only [information, zero_add, add_zero, add_assoc] using
    hr.variation.mixed Direction.zero hh hf

theorem opposite_profile_charge (hf : Direction f) (hp : Apart (G.net.cut (-f)) X) :
    chargeAt G.vacuum (G.net.cut f) (G.net.cut 0) X ≤
      chargeAt G.vacuum (G.net.cut 0) (G.net.cut (-f)) X := by
  apply chargeAt_le_of_midpoint
  intro F hF hX
  have hr := regular_information D hΩ hf.allowed_neg hF (hp.mono le_rfl hX)
  simpa only [information, zero_add, add_zero, ← add_assoc, neg_add_cancel, two_mul] using
    hr.variation.mixed Direction.zero hf hf

end UniqueCFT.Entropy.Pressure
end
