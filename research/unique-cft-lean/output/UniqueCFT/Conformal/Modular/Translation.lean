module

public import UniqueCFT.Conformal.Modular.Borchers
public import UniqueCFT.Conformal.Modular.Inclusion.Canonical
public import UniqueCFT.Conformal.Spectrum.Vacuum
public import UniqueCFT.Field.GNS.Unitary

/-!
# Borchers covariance of actual GNS translations

Every direction in the closed future cone, including a null direction,
has its own analytic translation axis. Consequently a geometric
one-sided inclusion on a standard algebra gives the modular action
on that physical translation, without a separate spectral assumption.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion Geometry.Wedge

variable {d : ℕ} [NeZero d] (R : WightmanFamily d)

/-- Physical translations in direction e as a flow of unitary motions. -/
def translationFlow (e : Point d) : Flow (Motion (space R)) where
  atTime t := translationUnitary R (t • e)
  add s t := by rw [add_smul, translationUnitary_add]

theorem translationFlow_apply (e : Point d) (t : ℝ) (x : space R) :
    translationFlow R e t x = translation R (t • e) x := rfl

theorem translationFlow_vacuum (e : Point d) (t : ℝ) :
    translationFlow R e t (vacuum R) = vacuum R := translation_vacuum R _

variable {R} {M : VonNeumannAlgebra (space R)} {e : Point d}
    (he : e ∈ closedFutureCone d) (h : StandardAt M (vacuum R))
    (hi : ∀ t : ℝ, 0 ≤ t → conjugate (translationUnitary R (t • e)) M ≤ M)

theorem translationFlow_axis (t : ℝ) (x : space R) :
    (Spectrum.axis R e he).act t x = translationFlow R e t x := by
  rw [Spectrum.axis_real]
  rfl

include he h hi

theorem translation_scale {r : ℝ} (hr : 0 < r) (t : ℝ) :
    boostAt (vacuum R) M r * translationUnitary R (t • e) =
      translationUnitary R ((r*t) • e) * boostAt (vacuum R) M r := by
  rw [boostAt_eq h]
  exact borchers_scale h.1 h.2 (translationFlow_axis he)
    (translationFlow_vacuum R e) hi hr t

theorem translation_reflect (t : ℝ) (x : space R) :
    polar (standard h.1 h.2) (translationUnitary R (t • e) x) =
      translationUnitary R ((-t) • e) (polar (standard h.1 h.2) x) :=
  borchers_reflection h.1 h.2 (translationFlow_axis he)
    (translationFlow_vacuum R e) hi t x

/-- A physical null or timelike translation is already a path for
the canonical wedge modular assignment. -/
theorem translation_path :
    Path (canonical (vacuum R)) M (conjugate (translationUnitary R e) M)
      (translationFlow R e) where
  fix := translationFlow_vacuum R e
  move := by
    change conjugate (translationUnitary R ((1:ℝ) • e)) M = _
    rw [one_smul]
  scale _ hr t := translation_scale he h hi hr t

end UniqueCFT.GNS
end
