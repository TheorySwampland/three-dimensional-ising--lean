module

public import UniqueCFT.Lattice.Report.Hidden
import Mathlib.Tactic.Ring

/-! Extending a spin marginal by the actual conditional private
letters preserves its full one-norm distance, with no extra factor
depending on the size of either hidden alphabet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Mixing MeasureTheory
open Entropy (Pattern readPattern)
open Seam (cell)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {V : Allowed P D} {A B : Finset Site}
    {X Y : SpinConfiguration → ℝ} {δ : ℝ}

theorem pinLaw_distance (lx : SpinLocal B X) (ly : SpinLocal B Y)
    (h : ∀ f, SpinLocal A f → (∀ σ, |f σ| ≤ 1) →
      |weightedMean ν X f - weightedMean ν Y f| ≤ δ) :
    (∑ a, |pinLaw ν X A a - pinLaw ν Y A a|) ≤ δ := by
  let g (a) : ℝ := if pinLaw ν Y A a ≤ pinLaw ν X A a then 1 else -1
  have hg (a) : |g a| ≤ 1 := by unfold g; split <;> norm_num
  have he (a) : |pinLaw ν X A a - pinLaw ν Y A a| =
      pinLaw ν X A a * g a - pinLaw ν Y A a * g a := by
    unfold g
    split
    next h₁ => simp [abs_of_nonneg (sub_nonneg.mpr h₁)]
    next h₂ => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h₂))]; ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, pinLaw_average ν lx g, pinLaw_average ν ly g]
  exact (le_abs_self _).trans
    (h _ (fun σ τ e => congrArg g (Transfer.reads_pattern A σ τ e)) (fun _ => hg _))

namespace Hidden

variable (H : Hidden V) (i : Site) (b : P.menu.A)

/-- The weight X includes the reported symbol b at the target. -/
def marginal (X : SpinConfiguration → ℝ) (u : H.State i) : ℝ :=
  pinLaw ν X (cell D i) u.1 * (H.posterior i b u.1).mass u.2

theorem marginal_nonneg (hx : ∀ σ, 0 ≤ X σ) (u : H.State i) :
    0 ≤ H.marginal i b X u :=
  mul_nonneg (pinLaw_nonneg ν hx _) (Law.positive _ _).le

theorem marginal_total (lx : SpinLocal B X) (hp : 0 < ∫ σ, X σ ∂ν.val.toMeasure) :
    ∑ u, H.marginal i b X u = 1 := by
  simp only [marginal, Fintype.sum_prod_type, ← Finset.mul_sum, Law.total, mul_one]
  exact pinLaw_total ν _ lx hp

theorem marginal_distance (X Y : SpinConfiguration → ℝ) :
    ∑ u, |H.marginal i b X u - H.marginal i b Y u| =
      ∑ w, |pinLaw ν X (cell D i) w - pinLaw ν Y (cell D i) w| := by
  simp only [marginal, Fintype.sum_prod_type, ← sub_mul, abs_mul, abs_of_pos (Law.positive _ _),
    ← Finset.mul_sum, Law.total, mul_one]

theorem marginal_mass (L : SpinConfiguration → ℝ) (u : H.State i) :
    H.marginal i b (fun σ => L σ * ((V.copies i).kernel σ).mass b) u =
      (∫ σ, L σ * (H.atom i b u * Collar.pin u.1 σ) ∂ν.val.toMeasure) /
        (∫ σ, L σ * ((V.copies i).kernel σ).mass b ∂ν.val.toMeasure) := by
  rw [marginal, pinLaw, div_mul_eq_mul_div, ← integral_mul_const,
    ← Collar.pin_integral ν u.1 (fun σ => L σ * ((V.copies i).kernel σ).mass b *
      (H.posterior i b u.1).mass u.2)]
  apply congrArg (· / _)
  apply integral_congr_ae
  refine ae_of_all _ fun σ => ?_
  dsimp only
  by_cases he : readPattern (cell D i) σ = u.1
  · have h := H.posterior_mass i b σ u.2
    rw [he] at h
    rw [h, mul_assoc (L σ), mul_div_cancel₀ _ (((V.copies i).kernel σ).positive b).ne',
      mul_assoc]
  · simp [Collar.pin, he]

end Hidden
end UniqueCFT.Report
end
