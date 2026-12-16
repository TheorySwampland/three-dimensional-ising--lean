module

public import UniqueCFT.Analysis.Rigidity.Approx.ConvPrepare
public import UniqueCFT.Analysis.Rigidity.Approx.Regularity
import Mathlib.Data.Nat.Find

/-! For a real analytic germ, the initial coefficient on the axis
is real. The constant term of the complex preparation unit is exactly
that coefficient, so the real part of the reciprocal is a real unit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.RealPreparation

open MvPowerSeries Approx IsLocalRing
open scoped Classical

variable {σ : Type} [Finite σ] {f : MvPowerSeries (Option σ) ℂ}

theorem prepare_series (hf : Conv f)
    (hr : ∀ j, (coeff (Finsupp.single none j) f).im = 0)
    (hn : ∃ j, coeff (Finsupp.single none j) f ≠ 0) :
    ∃ (n : ℕ) (p : Polynomial (MvPowerSeries σ ℂ)) (u : MvPowerSeries (Option σ) ℂ),
      Conv u ∧ constantCoeff u ≠ 0 ∧ (constantCoeff u).im = 0 ∧
      f = u * fromPoly p ∧ p.Monic ∧ p.natDegree = n ∧
      (∀ j, Conv (p.coeff j)) ∧ ∀ j < n, constantCoeff (p.coeff j) = 0 := by
  let n := Nat.find hn
  have hc : coeff (Finsupp.single none n) f ≠ 0 := Nat.find_spec hn
  have hl : ∀ j < n, coeff (Finsupp.single none j) f = 0 :=
    fun j hj => not_ne_iff.mp (Nat.find_min hn hj)
  obtain ⟨p,u,_,he,hp,hD,hP,hu⟩ := hf.preparation_full hc hl
  have ha : coeff (Finsupp.single none n) (fromPoly p) = 1 := by
    rw [← coeff_axis,axis_fromPoly hp hD,PowerSeries.coeff_X_pow_self]
  have h₀ : coeff (Finsupp.single none n) f = constantCoeff u := by
    rw [he,mul_comm u,axis_leading_mul (fromPoly_regular hp hD).2,ha,one_mul]
  refine ⟨n,p,u,hu,?_,?_,he,hp.monic,hD,hP,?_⟩
  · exact h₀.symm.trans_ne hc
  · rw [← h₀,hr]
  exact fun j hj => (maximal_iff _).mp (hp.mem (hj.trans_eq hD.symm))

theorem inverse_real {z : ℂ} (hz : z ≠ 0) (hi : z.im = 0) : (z⁻¹).re ≠ 0 := by
  have he : (z.re : ℂ) = z := Complex.ext rfl hi.symm
  have hr : z.re ≠ 0 := fun h => hz (he.symm.trans (by rw [h,Complex.ofReal_zero]))
  rw [← he,← Complex.ofReal_inv,Complex.ofReal_re]
  exact inv_ne_zero hr

end UniqueCFT.Rigidity.RealPreparation
end
