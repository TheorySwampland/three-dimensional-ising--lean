module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A dimension-free operator norm bound for the supported solution of a
positive Sylvester equation. The support condition removes the arbitrary
block from the kernel of the right density to the kernel of the left one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] {ρ χ X : Matrix ι ι ℝ} {K t : ℝ}

/-- The scalar estimate obtained by testing positivity on all real
linear combinations of a right singular vector and its image. -/
private theorem scalar_bound {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hK : 0 ≤ K)
    (h : ∀ c : ℝ, 0 ≤ K * a - 2 * c * (a + d * b) + c ^ 2 * b) : 4 * d ≤ K := by
  by_contra! hlt
  let c := d + K / 4
  have h₁ : K - 2 * c ≤ 0 := by unfold c; linarith
  have h₂ : c - 2 * d < 0 := by unfold c; linarith
  have h₃ : 0 < c := by unfold c; linarith
  have hh := add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg h₁ ha)
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h₃ h₂) hb)
  linarith only [hh, h c]

/-- Pair the stationarity equation against a right singular vector and
its image. There is no need to normalize either vector. -/
private theorem singular_pair (he : χ * X + t • (X * ρ) = ρ) (v : ι → ℝ)
    {s : ℝ} (hv : (Xᵀ * X) *ᵥ v = s • v) :
    (X *ᵥ v) ⬝ᵥ (ρ *ᵥ v) =
      (X *ᵥ v) ⬝ᵥ (χ *ᵥ (X *ᵥ v)) + t * s * (v ⬝ᵥ (ρ *ᵥ v)) := by
  have hh := congrArg (fun M => (X *ᵥ v) ⬝ᵥ (M *ᵥ v)) he.symm
  simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hh
  rw [hh, dotProduct_mulVec _ X, ← mulVec_transpose, mulVec_mulVec v Xᵀ X, hv,
    smul_dotProduct, smul_eq_mul, mul_assoc]

theorem singular_value_sq_le (hρ : ρ.PosSemidef) (hχ : χ.PosSemidef)
    (hK : 0 ≤ K) (hdom : ρ ≤ K • χ) (ht : 0 < t)
    (he : χ * X + t • (X * ρ) = ρ) (hker : ∀ v, ρ *ᵥ v = 0 → X *ᵥ v = 0)
    {v : ι → ℝ} (hv : v ≠ 0) {s : ℝ} (heig : (Xᵀ * X) *ᵥ v = s • v) :
    s ≤ K / (4 * t) := by
  have hb : 0 ≤ v ⬝ᵥ (ρ *ᵥ v) := by simpa using hρ.dotProduct_mulVec_nonneg v
  rcases hb.eq_or_lt with hb | hb
  · have hz : ρ *ᵥ v = 0 := hρ.dotProduct_mulVec_zero_iff.mp (by simpa using hb.symm)
    rw [← mulVec_mulVec, hker v hz, mulVec_zero] at heig
    rw [(smul_eq_zero.mp heig.symm).resolve_right hv]
    exact div_nonneg hK (by positivity)
  let u := X *ᵥ v
  have ha : 0 ≤ u ⬝ᵥ (χ *ᵥ u) := by simpa using hχ.dotProduct_mulVec_nonneg u
  have hbound : 4 * (t * s) ≤ K := by
    apply scalar_bound ha hb hK
    intro c
    have hq := hρ.dotProduct_mulVec_nonneg (u - c • v)
    have hku := (Matrix.le_iff.mp hdom).dotProduct_mulVec_nonneg u
    have hsym : v ⬝ᵥ (ρ *ᵥ u) = u ⬝ᵥ (ρ *ᵥ v) := by
      simpa using hρ.isHermitian.star_dotProduct_mulVec_comm v u
    have heq : u ⬝ᵥ (ρ *ᵥ v) = u ⬝ᵥ (χ *ᵥ u) + t * s * (v ⬝ᵥ (ρ *ᵥ v)) :=
      singular_pair he v heig
    simp only [star_trivial, mulVec_sub, sub_mulVec, mulVec_smul, smul_mulVec,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hq hku
    rw [hsym, heq] at hq
    linarith only [hq, hku]
  rw [le_div_iff₀' (by positivity : 0 < 4 * t), mul_assoc]
  exact hbound

variable [DecidableEq ι]

private theorem norm_eq_eigenvalue_norm {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    ‖A‖ = ‖h.eigenvalues‖ := by
  conv_lhs => rw [h.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal, RCLike.ofReal_real_eq_id, Function.id_comp]

/-- The optimal solution can be singular. Only its action on the kernel
of the right density must be fixed. -/
theorem norm_le_of_sylvester (hρ : ρ.PosSemidef) (hχ : χ.PosSemidef)
    (hK : 0 ≤ K) (hdom : ρ ≤ K • χ) (ht : 0 < t)
    (he : χ * X + t • (X * ρ) = ρ) (hker : ∀ v, ρ *ᵥ v = 0 → X *ᵥ v = 0) :
    ‖X‖ ≤ Real.sqrt K / (2 * Real.sqrt t) := by
  have h : (Xᵀ * X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), div_pow, mul_pow,
    Real.sq_sqrt ht.le, Real.sq_sqrt hK, show (2 : ℝ) ^ 2 = 4 by norm_num,
    sq, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial,
    norm_eq_eigenvalue_norm h.isHermitian]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (h.eigenvalues_nonneg i)]
  apply singular_value_sq_le hρ hχ hK hdom ht he hker _ (h.isHermitian.mulVec_eigenvectorBasis i)
  exact fun hz => h.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
    ((WithLp.ofLp_eq_zero 2).mp hz)

end UniqueCFT.Entropy.Kosaki
end
