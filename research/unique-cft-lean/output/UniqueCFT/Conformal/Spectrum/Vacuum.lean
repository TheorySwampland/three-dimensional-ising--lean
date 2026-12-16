module

public import UniqueCFT.Field.Spectrum.Positive
public import UniqueCFT.Conformal.Spectrum.Heat
public import UniqueCFT.Conformal.Domain.Frame

/-! Actual GNS translations in any closed future direction. The heat
semigroup and the tube axis come from one continuation of the original
unitary group and both fix the original vacuum vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open Diamond.Domain
open scoped InnerProductSpace

variable {d : ℕ} [NeZero d] (R : WightmanFamily d) (e : Point d)
    (he : e ∈ closedFutureCone d)

/-- Imaginary time evolution in the GNS Hilbert space of R. -/
def heat : Heat (timeGroup R e) := groupHeat (positiveSpectrum R e he)

/-- Complex translation on the very same space. -/
def axis : TubeAxis (space R) := groupAxis (positiveSpectrum R e he)

theorem axis_real (t : ℝ) : (axis R e he).act t = translation R (t • e) := by
  ext x
  exact continuation_real (positiveSpectrum R e he) t x

theorem axis_vertical (u : ℝ) (x : space R) :
    (axis R e he).act (vertical u) x = (heat R e he).T u x := rfl

theorem axis_vacuum {z : ℂ} (hz : 0 ≤ z.im) :
    (axis R e he).act z (vacuum R) = vacuum R :=
  continuation_vacuum (positiveSpectrum R e he) (timeGroup_vacuum R e) hz

theorem heat_vacuum {u : ℝ} (hu : 0 ≤ u) : (heat R e he).T u (vacuum R) = vacuum R :=
  axis_vacuum R e he (z := vertical u) (by simpa using hu)

include he in
theorem energy_nonneg {x : space R} (hx : x ∈ (timeGroup R e).generatorDomain) :
    0 ≤ (⟪x, energy (timeGroup R e) x⟫_ℂ).re :=
  energy_nonneg_of_heat (heat R e he) hx

/-- Commutation with real translations persists at all upper complex times. -/
theorem axis_translation {z : ℂ} (hz : 0 ≤ z.im) (a : Point d) (x : space R) :
    (axis R e he).act z (translation R a x) =
      translation R a ((axis R e he).act z x) := by
  refine ((axis R e he).upper (translation R a x)).unique
    (((axis R e he).upper x).map (translation R a) (fun y => (norm_translation R a y).le))
    (fun t => ?_) hz
  rw [axis_real, ← ContinuousLinearMap.comp_apply, ← translation_add,
    ← ContinuousLinearMap.comp_apply, ← translation_add, add_comm]

theorem axis_preserves (time : Point d) {z : ℂ} (hz : 0 ≤ z.im) :
    PreservesTime (timeGroup R time) ((axis R e he).act z) :=
  fun t x => axis_translation R e he hz (t • time) x

theorem heat_translation {u : ℝ} (hu : 0 ≤ u) (a : Point d) (x : space R) :
    (heat R e he).T u (translation R a x) =
      translation R a ((heat R e he).T u x) :=
  axis_translation R e he (z := vertical u) (by simpa using hu) a x

end UniqueCFT.GNS.Spectrum
end
