module

public import UniqueCFT.Analysis.Rigidity.Approx.PowerDivision
public import UniqueCFT.Analysis.Rigidity.Approx.Contact

/-! If divisibility survives approximation through the order of
the distinguished axis, its quotient is still a unit. Its constant
term is read from a single coefficient of the product. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries IsLocalRing

variable {σ : Type} {a b h g : MvPowerSeries (Option σ) ℂ} {n : ℕ}

theorem fromPoly_regular {A : Polynomial (MvPowerSeries σ ℂ)}
    (hA : A.IsDistinguishedAt (maximalIdeal _)) (hn : A.natDegree = n) :
    coeff (Finsupp.single none n) (fromPoly A) ≠ 0 ∧
      ∀ j < n, coeff (Finsupp.single none j) (fromPoly A) = 0 := by
  simpa only [mul_one,pow_one] using axis_power hA hn 1

theorem axis_leading_mul (hl : ∀ j < n, coeff (Finsupp.single none j) a = 0)
    (v : MvPowerSeries (Option σ) ℂ) :
    coeff (Finsupp.single none n) (a*v) =
      coeff (Finsupp.single none n) a * constantCoeff v := by
  rw [← coeff_axis,map_mul,PowerSeries.coeff_mul,Finset.sum_eq_single (n,0)]
  · rw [coeff_axis,coeff_axis,Finsupp.single_zero,coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨j,k⟩ hj hk
    have he : j + k = n := Finset.mem_antidiagonal.mp hj
    have hlt : j < n := by
      by_contra h
      exact hk (Prod.ext (show j = n by omega) (show k = 0 by omega))
    rw [coeff_axis,hl j hlt,zero_mul]
  simp

theorem dvd_unit_of_same (ha : coeff (Finsupp.single none n) a ≠ 0)
    (hl : ∀ j < n, coeff (Finsupp.single none j) a = 0)
    (hs : Same (n+1) b a) (hg : Same (n+1) g h) (hu : Associated h a)
    (hd : b ∣ g) : Associated g b := by
  obtain ⟨u,rfl⟩ := hu.symm
  obtain ⟨v,rfl⟩ := hd
  have hs' (j : ℕ) (hj : j ≤ n) :
      coeff (Finsupp.single none j) b = coeff (Finsupp.single none j) a :=
    hs _ (by rw [Finsupp.degree_single]; exact Nat.lt_succ_of_le hj)
  have hb : ∀ j < n, coeff (Finsupp.single none j) b = 0 :=
    fun j hj => (hs' j hj.le).trans (hl j hj)
  have he := hg (Finsupp.single none n) (by rw [Finsupp.degree_single]; exact Nat.lt_succ_self _)
  rw [axis_leading_mul hb,axis_leading_mul hl,hs' n le_rfl] at he
  apply associated_mul_unit_left
  rw [isUnit_iff_constantCoeff,mul_left_cancel₀ ha he]
  exact isUnit_constantCoeff _ u.isUnit

end UniqueCFT.Rigidity.Approx
end
