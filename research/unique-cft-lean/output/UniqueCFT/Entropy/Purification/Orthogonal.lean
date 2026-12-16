module

public import UniqueCFT.Entropy.Purification.Graph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Orthogonal real trial spaces

Taking adjoints makes each trial map real linear. Commutation moves
the adjoint of the rectangular intertwiner back to the first coordinate.
The reciprocal choice of the spectral parameter gives equal weights
to the two resulting real inner products.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Purification

open Amplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι]

omit [InnerProductSpace ℂ H] [Fintype ι] in
private theorem pair_add_eq (x y : H) (z w : Space ι H) :
    pair x z + pair y w = pair (x+y) (z+w) := rfl

omit [Fintype ι] in
private theorem pair_smul_eq (a : ℝ) (x : H) (z : Space ι H) :
    a • pair x z = pair (a • x) (a • z) := rfl

variable [CompleteSpace H] (M : VonNeumannAlgebra H) (ξ : H) (η : Space ι H)

def directSpace (t p : ℝ) : Submodule ℝ (Pair ι H) where
  carrier := Set.range fun X : ↥M => direct ξ η t p X.val
  zero_mem' := by
    refine ⟨⟨0, zero_mem M⟩, ?_⟩
    have hd : diag ι (0 : H →L[ℂ] H) η = 0 := rfl
    simp only [direct, star_zero, zero_apply, hd, smul_zero]
    rfl
  add_mem' := by
    rintro _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩
    refine ⟨⟨X.val+Y.val, add_mem X.property Y.property⟩, ?_⟩
    have hd : diag ι (star X.val + star Y.val) η =
        diag ι (star X.val) η + diag ι (star Y.val) η := rfl
    simp only [direct, star_add, hd, add_apply, smul_add, pair_add_eq]
  smul_mem' := by
    rintro a _ ⟨X,rfl⟩
    refine ⟨⟨(a:ℂ) • X.val, M.toStarSubalgebra.smul_mem X.property a⟩, ?_⟩
    have hd : diag ι ((a:ℂ) • star X.val) η = (a:ℂ) • diag ι (star X.val) η := rfl
    simp only [direct, star_smul, Complex.star_def, Complex.conj_ofReal, hd, smul_apply,
      pair_smul_eq]
    rw [Complex.coe_smul, Complex.coe_smul, smul_comm t a, smul_comm _ a]

theorem range_direct (t p : ℝ) :
    Set.range (fun X : ↥M => direct ξ η t p X.val) = (directSpace M ξ η t p : Set (Pair ι H)) :=
  rfl

def dualSpace (t p : ℝ) : Submodule ℝ (Pair ι H) where
  carrier := Set.range fun B : ↥(intertwiners ι M) => dual ξ η t p B.val
  zero_mem' := by
    refine ⟨⟨0, zero_mem _⟩, ?_⟩
    simp only [dual, map_zero, zero_apply, smul_zero, neg_zero]
    rfl
  add_mem' := by
    rintro _ _ ⟨B,rfl⟩ ⟨C,rfl⟩
    refine ⟨⟨B.val+C.val, add_mem B.property C.property⟩, ?_⟩
    simp only [dual, map_add, add_apply, smul_add, neg_add, pair_add_eq]
  smul_mem' := by
    rintro a _ ⟨B,rfl⟩
    refine ⟨⟨(a:ℂ) • B.val, (intertwiners ι M).smul_mem _ B.property⟩, ?_⟩
    simp only [dual, map_smulₛₗ, Complex.conj_ofReal, smul_apply, pair_smul_eq, smul_neg]
    rw [Complex.coe_smul, Complex.coe_smul, smul_comm t a, smul_comm _ a]

theorem range_dual (t p : ℝ) :
    Set.range (fun B : ↥(intertwiners ι M) => dual ξ η t p B.val) =
      (dualSpace M ξ η t p : Set (Pair ι H)) := rfl

private theorem re_smul_inner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (a b : ℝ) (x y : K) :
    (inner ℂ (a • x) (b • y)).re = (a*b) * (inner ℂ x y).re := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul, mul_assoc]

theorem direct_orthogonal_dual {t p : ℝ} (ht : 0 < t) (hp : 0 < p)
    (X : ↥M) (B : ↥(intertwiners ι M)) :
    (inner ℂ (direct ξ η t p X.val) (dual ξ η (p^2/t) p B.val)).re = 0 := by
  have hw : Real.sqrt (t*p) * Real.sqrt (p^2/t*p) = t * (p^2/t) := by
    rw [← Real.sqrt_mul (by positivity), show t*p*(p^2/t*p) = (t * (p^2/t))^2 by
      field_simp, Real.sqrt_sq (by positivity)]
  have hi : (inner ℂ (diag ι (star X.val) η) (B.val.adjoint ξ)).re =
      (inner ℂ (X.val ξ) (B.val η)).re := by
    rw [ContinuousLinearMap.adjoint_inner_right, B.property _ (star_mem X.property),
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ← inner_conj_symm (𝕜 := ℂ) (X.val ξ) (B.val η), Complex.conj_re]
  rw [direct, dual, inner_pair, inner_neg_right, Complex.add_re, Complex.neg_re,
    re_smul_inner, re_smul_inner, hw, hi, add_neg_cancel]

end UniqueCFT.Entropy.PulseWord.Algebra.Purification
end
