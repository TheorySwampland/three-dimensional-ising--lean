module

public import UniqueCFT.Analysis.Rigidity.Approx.Triangular
public import UniqueCFT.Analysis.Rigidity.Approx.ConvShear
public import UniqueCFT.Analysis.Rigidity.Approx.Regularity
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! An extra coordinate factor makes the order strictly positive,
including when all diagonal derivatives are units. A single shear
and a single distinguished divisor then work for every coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ τ δ : Type} {n : ℕ} {g : Fin n → MvPowerSeries δ ℂ} {j : Fin n ↪ δ}

def diagonal (g : Fin n → MvPowerSeries δ ℂ) (j : Fin n ↪ δ) : MvPowerSeries δ ℂ :=
  ∏ i, pderiv (j i) (g i)

theorem conv_diagonal (hc : ∀ i, Conv (g i)) : Conv (diagonal g j) :=
  Conv.prod _ fun i _ => (hc i).pderiv _

variable [Finite δ] {w : δ → MvPowerSeries τ ℂ}

theorem subst_diagonal (hw : ∀ i, constantCoeff (w i) = 0) (g : Fin n → MvPowerSeries δ ℂ)
    (j : Fin n ↪ δ) : subst w (diagonal g j) = ∏ i, subst w (pderiv (j i) (g i)) := by
  have hs := hasSubst_of_constantCoeff_zero hw
  simp only [diagonal,← substAlgHom_apply hs,map_prod]

theorem Triangular.diagonal_ne (ht : Triangular g j w) :
    subst w (diagonal g j) ≠ 0 := by
  rw [subst_diagonal ht.centered]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => ht.diag i

theorem diagonal_dvd (hw : ∀ i, constantCoeff (w i) = 0) (i : Fin n) :
    subst w (pderiv (j i) (g i)) ∣ subst w (diagonal g j) := by
  rw [subst_diagonal hw]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

variable [Finite σ] {W : δ → MvPowerSeries (Option σ) ℂ}

theorem shear_subst (m : σ → ℕ) (hw : ∀ i, constantCoeff (W i) = 0)
    (F : MvPowerSeries δ ℂ) :
    shear m (subst W F) = subst (fun i => shear m (W i)) F := by
  simp only [shear_apply,subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hw) (shift_has m)]

theorem unshear_subst (m : σ → ℕ) (hw : ∀ i, constantCoeff (W i) = 0)
    (F : MvPowerSeries δ ℂ) :
    (shear m).symm (subst W F) = subst (fun i => (shear m).symm (W i)) F := by
  simp only [unshear_apply,subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hw)
    (unshift_has m)]

theorem Triangular.distinguished (ht : Triangular g j W) :
    ∃ (m : σ → ℕ) (A : Polynomial (MvPowerSeries σ ℂ)),
      A.IsDistinguishedAt (IsLocalRing.maximalIdeal _) ∧ 0 < A.natDegree ∧
      Associated (X none * subst (fun i => shear m (W i)) (diagonal g j)) (fromPoly A) := by
  have hx : (X none : MvPowerSeries (Option σ) ℂ) ≠ 0 := by
    intro h
    have he := coeff_index_single_self_X (R := ℂ) (none : Option σ)
    rw [h,map_zero] at he
    exact zero_ne_one he
  obtain ⟨m,A,u,hA,hu,he⟩ := prepare_nonzero (mul_ne_zero hx ht.diagonal_ne)
  rw [map_mul,shear_X,shift,shear_subst m ht.centered] at he
  refine ⟨m,A,hA,?_,by rw [he]; exact associated_unit_mul_left _ u hu⟩
  by_contra hn
  have hd : A.natDegree = 0 := Nat.eq_zero_of_not_pos hn
  have hc := (fromPoly_regular hA hd).1
  rw [Finsupp.single_zero,coeff_zero_eq_constantCoeff_apply] at hc
  have hz := congrArg (constantCoeff (σ := Option σ) (R := ℂ)) he
  rw [map_mul,constantCoeff_X,zero_mul,map_mul] at hz
  exact mul_ne_zero (hu.map constantCoeff).ne_zero hc hz.symm

end UniqueCFT.Rigidity.Approx
end
