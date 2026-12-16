module

public import UniqueCFT.Analysis.Rigidity.Approx.First
public import UniqueCFT.Analysis.Rigidity.Approx.Preparation
public import UniqueCFT.Analysis.Rigidity.Approx.Shear
import Mathlib.Data.Fintype.BigOperators

/-! After a suitable triangular substitution every nonzero formal
series has a nonzero restriction to the distinguished axis. Only the
unique lowest weighted monomial contributes to its first coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ : Type}

def axis (σ : Type) : MvPowerSeries (Option σ) ℂ →+* PowerSeries ℂ :=
  (PowerSeries.map (constantCoeff (σ := σ))).comp (optionEquivLeft σ ℂ).toRingEquiv.toRingHom

theorem coeff_axis (f : MvPowerSeries (Option σ) ℂ) (n : ℕ) :
    PowerSeries.coeff n (axis σ f) = coeff (Finsupp.single none n) f := by
  change PowerSeries.coeff n (PowerSeries.map constantCoeff (optionEquivLeft σ ℂ f)) = _
  rw [PowerSeries.coeff_map,← coeff_zero_eq_constantCoeff_apply,
    coeff_coeff_optionEquivLeft,Finsupp.optionElim_zero]

theorem axis_none : axis σ (X none) = PowerSeries.X := by
  change PowerSeries.map constantCoeff (optionEquivLeft σ ℂ (X none)) = _
  rw [optionEquivLeft_X_none,PowerSeries.map_X]

theorem axis_some (i : σ) : axis σ (X (some i)) = 0 := by
  change PowerSeries.map constantCoeff (optionEquivLeft σ ℂ (X (some i))) = _
  rw [optionEquivLeft_X_some,PowerSeries.map_C,constantCoeff_X,map_zero]

theorem shear_product [Fintype σ] (m : σ → ℕ) (d : Option σ →₀ ℕ) (j : ℕ) :
    coeff (Finsupp.single none j) (d.prod fun i k => shift m i ^ k) =
      if j = partialWeight Finset.univ m d then 1 else 0 := by
  rw [← coeff_axis,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_option]
  simp only [map_mul,map_pow,map_prod,shift,axis_none,map_add,axis_some,zero_add,
    ← pow_mul,Finset.prod_pow_eq_pow_sum,← pow_add]
  exact PowerSeries.coeff_X_pow j (partialWeight Finset.univ m d)

variable [Finite σ] {g : MvPowerSeries (Option σ) ℂ}

theorem exists_regular (hg : g ≠ 0) :
    ∃ m : σ → ℕ, ∃ n : ℕ, coeff (Finsupp.single none n) (shear m g) ≠ 0 ∧
      ∀ j < n, coeff (Finsupp.single none j) (shear m g) = 0 := by
  classical
  let _ := Fintype.ofFinite σ
  let S := {d : Option σ →₀ ℕ | coeff d g ≠ 0}
  have hs : S.Nonempty := by
    by_contra h
    exact hg (eq_zero_iff_forall_coeff_zero.mpr fun d => by_contra fun hn => h ⟨d,hn⟩)
  obtain ⟨m,d,hd,hmin⟩ := first_weight hs
  let n := partialWeight Finset.univ m d
  refine ⟨m,n,?_,?_⟩
  · rw [shear_apply,coeff_subst (shift_has m),finsum_eq_single _ d]
    · rw [shear_product,ite_eq_left rfl,smul_eq_mul,mul_one]
      exact hd
    intro e he
    by_cases hx : coeff e g = 0
    · rw [hx,zero_smul]
    rw [shear_product,ite_eq_right (show n ≠ partialWeight Finset.univ m e from
      fun h => he (hmin e hx h.ge)),smul_zero]
  intro j hj
  rw [shear_apply,coeff_subst (shift_has m)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro e
  by_cases hx : coeff e g = 0
  · rw [hx,zero_smul]
  have ht : j ≠ partialWeight Finset.univ m e := by
    intro he
    have h := hmin e hx (he.ge.trans hj.le)
    rw [h] at he
    exact hj.ne he
  rw [shear_product,ite_eq_right ht,smul_zero]

theorem prepare_nonzero (hg : g ≠ 0) :
    ∃ (m : σ → ℕ) (p : Polynomial (MvPowerSeries σ ℂ)) (u : MvPowerSeries (Option σ) ℂ),
      p.IsDistinguishedAt (IsLocalRing.maximalIdeal (MvPowerSeries σ ℂ)) ∧
      IsUnit u ∧ shear m g = u * fromPoly p := by
  obtain ⟨m,_,hc,hl⟩ := exists_regular hg
  obtain ⟨p,u,hp,_,hu,he⟩ := preparation hc hl
  exact ⟨m,p,u,hp,hu,he⟩

end UniqueCFT.Rigidity.Approx
end
