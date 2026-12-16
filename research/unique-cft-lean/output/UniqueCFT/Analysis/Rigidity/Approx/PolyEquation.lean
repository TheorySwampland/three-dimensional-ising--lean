module

public import UniqueCFT.Analysis.Rigidity.Approx.PolySpecialize
public import UniqueCFT.Analysis.Rigidity.Approx.ConvPoly
public import UniqueCFT.Analysis.Rigidity.Approx.PowerDivision
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Divide before specializing the coefficients. Uniqueness of the
formal remainder identifies divisibility after each specialization
with a finite system of convergent equations in one fewer variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Universal

open MvPowerSeries

variable {σ δ : Type} [Finite σ] [Finite δ] {n D L t : ℕ}
    {P : δ → Polynomial (MvPowerSeries σ ℂ)}
    {z : CoeffVar δ n D → MvPowerSeries σ ℂ}

theorem remainder_iff (hz : ∀ i, constantCoeff (z i) = 0)
    {R : Polynomial (MvPowerSeries (CoeffVar δ n D) ℂ)} (hr : R.degree < ↑(n*L)) :
    (fromPoly (divisor z))^L ∣ fromPoly (R.map (coeffMap hz)) ↔
      ∀ j : Fin (n*L), subst z (R.coeff j.val) = 0 := by
  have hb : (R.map (coeffMap hz)).degree < ↑(n*L) := Polynomial.degree_map_le.trans_lt hr
  constructor
  · intro h j
    have he := polynomial_dvd_zero (divisor_distinguished hz) (divisor_degree z) hb h
    have ht := congrArg (fun p : Polynomial (MvPowerSeries σ ℂ) => p.coeff j.val) he
    rwa [Polynomial.coeff_map,coeffMap_apply,Polynomial.coeff_zero] at ht
  intro hh
  have he : R.map (coeffMap hz) = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    rw [Polynomial.coeff_zero]
    rcases lt_or_ge j (n*L) with hj|hj
    · rw [Polynomial.coeff_map,coeffMap_apply]
      exact hh ⟨j,hj⟩
    exact (Polynomial.degree_lt_iff_coeff_zero _ _).mp hb j hj
  rw [he,fromPoly,fromPoly,Polynomial.coe_zero,map_zero]
  exact dvd_zero _

theorem equations (n D L t : ℕ) (hP : ∀ k, constantCoeff (fromPoly (P k)) = 0)
    {g : MvPowerSeries δ ℂ} (hg : Conv g) :
    ∃ F : Fin (n*L) → MvPowerSeries (CoeffVar δ n D) ℂ, (∀ j, Conv (F j)) ∧
      ∀ z : CoeffVar δ n D → MvPowerSeries σ ℂ, (∀ i, constantCoeff (z i) = 0) →
        ((fromPoly (divisor z))^L ∣ test (origin D P) z t g ↔ ∀ j, subst z (F j) = 0) := by
  let u := free δ n D
  have hu : ∀ i, constantCoeff (u i) = 0 := free_centered
  have hc : ∀ i, Conv (u i) := free_conv
  obtain ⟨ha,hb⟩ := axis_power (divisor_distinguished hu) (divisor_degree u) L
  obtain ⟨q,R,_,hR,he,hr⟩ := (conv_test hP hu hc t hg).division_poly
    ((conv_divisor hc).pow L) ha hb
  refine ⟨fun j => R.coeff j.val,fun j => hR j.val,?_⟩
  intro z hz
  have ht := congrArg (subst (extend z)) he
  have hs := hasSubst_of_constantCoeff_zero (extend_centered hz)
  unfold u at ht
  rw [test_subst hP hz,subst_add hs,subst_mul hs,subst_pow hs,divisor_subst hz,
    extended_fromPoly hz] at ht
  rw [ht,dvd_add_right (dvd_mul_left _ _)]
  exact remainder_iff hz hr

end UniqueCFT.Rigidity.Approx.Universal
end
