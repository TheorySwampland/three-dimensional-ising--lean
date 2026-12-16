module

public import UniqueCFT.Entropy.Pulse.Antiunitary
public import UniqueCFT.Entropy.Pulse.Moving
public import UniqueCFT.Geometry.Pulse.Mirror

/-! Equal conditional losses for runs of either sign. The hypothesis is
covariance of the local algebras under the antiunitary reflection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R L h τ k C : ℝ} {F : ℝ → ℝ → ℝ}

/-- Reflection covariance is needed only on open spacetime regions. -/
structure Reflection (N : Net H) (Ω : H) where
  J : Conjugation H
  fixes : J.act Ω = Ω
  image : ∀ U, IsOpen U → J.image (N.alg U) = N.alg (reflect '' U)

theorem Reflection.pulse (hJ : Reflection N Ω) (hΩ : ‖Ω‖ = 1) (R L h τ k : ℝ) :
    info N Ω R L (bend h τ k) (drift h τ k) =
      info N Ω R L (bend h τ (-k)) (drift h τ (-k)) := by
  let D := N.alg (disk R)
  let S := pulseArm R L h τ k
  have hi (i : Bool) : hJ.J.image (N.alg (S i)) = N.alg (pulseArm R L h τ (-k) i) :=
    (hJ.image _ (isOpen_arm _ _ _ _ _)).trans (congrArg N.alg (reflect_pulseArm _ _ _ _ _ _))
  have hd : hJ.J.image D = D :=
    (hJ.image _ (isOpen_disk _)).trans (congrArg N.alg (reflect_disk _))
  have he := hJ.J.charge_eq hΩ D (join D (N.alg (S false))) (N.alg (S true))
  rw [hJ.J.image_join, hd, hi, hi, hJ.fixes] at he
  exact he.symm

theorem ReadsRun.reflect {T : Path.Table Ω F h C} {m : ℕ}
    (hr : ∀ i, ReadsRun T N R τ k m i) (hJ : Reflection N Ω) (hΩ : ‖Ω‖ = 1) :
    Path.arm T.loss true m = Path.arm T.loss false m := by
  apply congrArg ENNReal.toReal
  exact (hr true).trans ((hJ.pulse hΩ R (m*h) h τ k).trans (hr false).symm)

end UniqueCFT.Entropy.Pulse
end
