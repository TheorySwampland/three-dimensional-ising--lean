module

public import UniqueCFT.Analysis.Rigidity.Approx.Regular

/-! Division by a power of a distinguished polynomial gives centered
remainders for centered inputs. No polynomial below the degree bound
can represent zero in the quotient except the zero polynomial. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries IsLocalRing

variable {σ : Type} {A R : Polynomial (MvPowerSeries σ ℂ)} {n L : ℕ}
    {f : MvPowerSeries (Option σ) ℂ}
    (hA : A.IsDistinguishedAt (maximalIdeal (MvPowerSeries σ ℂ))) (hn : A.natDegree = n)

include hA hn

theorem axis_fromPoly : axis σ (fromPoly A) = PowerSeries.X ^ n := by
  apply PowerSeries.ext
  intro j
  change PowerSeries.coeff j (PowerSeries.map constantCoeff
    (optionEquivLeft σ ℂ ((optionEquivLeft σ ℂ).symm (A : PowerSeries _)))) = _
  rw [AlgEquiv.apply_symm_apply,PowerSeries.coeff_map,Polynomial.coeff_coe,
    PowerSeries.coeff_X_pow,← hn]
  rcases lt_trichotomy j A.natDegree with hj|hj|hj
  · rw [ite_eq_right hj.ne]
    exact (maximal_iff _).mp (hA.mem hj)
  · rw [ite_eq_left hj,hj,hA.monic.coeff_natDegree,map_one]
  rw [ite_eq_right hj.ne',Polynomial.coeff_eq_zero_of_natDegree_lt hj,map_zero]

theorem axis_power (L : ℕ) :
    coeff (Finsupp.single none (n*L)) ((fromPoly A)^L) ≠ 0 ∧
      ∀ j < n*L, coeff (Finsupp.single none j) ((fromPoly A)^L) = 0 := by
  have he : axis σ ((fromPoly A)^L) = PowerSeries.X ^ (n*L) := by
    rw [map_pow,axis_fromPoly hA hn,pow_mul]
  constructor
  · rw [← coeff_axis,he,PowerSeries.coeff_X_pow_self]
    exact one_ne_zero
  intro j hj
  rw [← coeff_axis,he,PowerSeries.coeff_X_pow,ite_eq_right hj.ne]

variable [Finite σ]

theorem division_pow (hpos : 0 < n) (hL : 0 < L) (hf : constantCoeff f = 0) :
    ∃ q, ∃ p : Polynomial (MvPowerSeries σ ℂ), f = q * (fromPoly A)^L + fromPoly p ∧
      p.degree < ↑(n*L) ∧ constantCoeff (fromPoly p) = 0 := by
  obtain ⟨hc,hl⟩ := axis_power hA hn L
  obtain ⟨q,p,he,hp⟩ := division_poly f hc hl
  have hz := hl 0 (Nat.mul_pos hpos hL)
  rw [Finsupp.single_zero,coeff_zero_eq_constantCoeff_apply] at hz
  refine ⟨q,p,he,hp,?_⟩
  rwa [he,map_add,map_mul,hz,mul_zero,zero_add] at hf

theorem polynomial_dvd_zero (hr : R.degree < ↑(n*L))
    (hd : (fromPoly A)^L ∣ fromPoly R) : R = 0 := by
  have := formal_complete σ ℂ
  let G := optionEquivLeft σ ℂ ((fromPoly A)^L)
  obtain ⟨hc,hl⟩ := axis_power hA hn L
  have h₁ : PowerSeries.IsWeierstrassDivision (R : PowerSeries _) G 0 R := by
    refine ⟨?_,by rw [mul_zero,zero_add]⟩
    change R.degree < ↑(PowerSeries.order (PowerSeries.map (residue (MvPowerSeries σ ℂ))
      (optionEquivLeft σ ℂ ((fromPoly A)^L)))).toNat
    rwa [axis_order hc hl,ENat.toNat_natCast]
  obtain ⟨q,hq⟩ := hd
  have h₂ : PowerSeries.IsWeierstrassDivision (R : PowerSeries _) G
      (optionEquivLeft σ ℂ q) 0 := by
    refine ⟨by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _,?_⟩
    have he := congrArg (optionEquivLeft σ ℂ) hq
    rw [fromPoly,AlgEquiv.apply_symm_apply,map_mul] at he
    rwa [Polynomial.coe_zero,add_zero]
  exact (PowerSeries.IsWeierstrassDivision.elim (axis_ne_zero hc) h₁ h₂).2

end UniqueCFT.Rigidity.Approx
end
