module

public import UniqueCFT.Conformal.FiniteChain.Block
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Linarith

/-! The averaged middle row as an ambient map, independent of the
commuting partner. Extend from the vacuum orbit of the entire
commutant of the finite matrix factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel

open Amplification
open scoped Classical InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q F : VonNeumannAlgebra H} {Ω : H} {n : ℕ} (e : Chart F n) (r : Panel H)
    {X f : H →L[ℂ] H}

theorem commutant_cyclic (hQ : UniqueCFT.Modular.Cyclic Q Ω) (hF : Apart F Q) :
    UniqueCFT.Modular.Cyclic F.commutant Ω := by
  intro x
  apply closure_mono _ (hQ x)
  rintro _ ⟨A,rfl⟩
  exact ⟨⟨A.val,hF.symm A.property⟩,rfl⟩

/-- Fixed-row action on the dense algebraic orbit. -/
def diagonalLinear (F : VonNeumannAlgebra H) (f : H →L[ℂ] H) :
    F.commutant.toStarSubalgebra →ₗ[ℂ] r.Total where
  toFun X := r.block 1 1 (f * X.val) r.vacuum
  map_add' A B := by
    rw [block_apply,block_apply,block_apply,← map_add]
    apply congrArg
    apply PiLp.ext
    intro k
    simp only [diag_apply,PiLp.add_apply,mul_apply_eq_comp]
    exact map_add f (A.val _) (B.val _)
  map_smul' z A := by
    rw [block_apply,block_apply,RingHom.id_apply,← map_smul]
    apply congrArg
    apply PiLp.ext
    intro k
    simp only [diag_apply,PiLp.smul_apply,mul_apply_eq_comp]
    exact map_smul f z (A.val _)

/-- The map is shared by every possible standard commuting partner. -/
def diagonalMap (F : VonNeumannAlgebra H) (Ω : H) (f : H →L[ℂ] H) : H →L[ℂ] r.Total :=
  (r.diagonalLinear F f).extendOfNorm (orbitMap F.commutant Ω)

theorem diagonal_inner (ha : (r.row 1).form = e.average (expect Ω))
    (f : H →L[ℂ] H) (hX : X ∈ F.commutant)
    {Z : r.Total →L[ℂ] r.Total} {N : VonNeumannAlgebra H}
    (hZ : Z ∈ r.algebra N) {z : H →L[ℂ] H} (hz : entry Z 1 1 = diag r.Label z) :
    ⟪r.block 1 1 (f * X) r.vacuum, Z r.vacuum⟫_ℂ =
      ⟪X Ω, e.erase (star f * z) Ω⟫_ℂ := by
  rw [r.inner_entry hZ hz,ha,star_mul,mul_assoc]
  change expect Ω (e.erase _) = _
  rw [e.mul_erase (star_mem hX),expect_star_mul]

theorem diagonal_sq (ha : (r.row 1).form = e.average (expect Ω))
    (f : H →L[ℂ] H) (hX : X ∈ F.commutant) :
    ‖r.block 1 1 (f * X) r.vacuum‖ ^ 2 =
      (⟪X Ω, e.erase (star f * f) (X Ω)⟫_ℂ).re := by
  rw [block_sq,ha,star_mul,← mul_assoc, mul_assoc (star X)]
  change (expect Ω (e.erase _)).re = _
  rw [e.erase_mul _ hX,e.mul_erase (star_mem hX),mul_assoc,expect_star_mul,mul_apply_eq_comp]

theorem diagonalMap_apply (ha : (r.row 1).form = e.average (expect Ω))
    (hF : UniqueCFT.Modular.Cyclic F.commutant Ω)
    (f : H →L[ℂ] H) (hX : X ∈ F.commutant) :
    r.diagonalMap F Ω f (X Ω) = r.block 1 1 (f * X) r.vacuum := by
  let A := e.erase (star f * f)
  have hd : DenseRange (orbitMap F.commutant Ω) := hF
  have hb (Y : F.commutant.toStarSubalgebra) :
      ‖r.diagonalLinear F f Y‖ ≤ Real.sqrt ‖A‖ * ‖orbitMap F.commutant Ω Y‖ := by
    change ‖r.block 1 1 (f * Y.val) r.vacuum‖ ≤ Real.sqrt ‖A‖ * ‖Y.val Ω‖
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      diagonal_sq e r ha f Y.property,mul_pow,Real.sq_sqrt (norm_nonneg _)]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (A.le_opNorm (Y.val Ω)) (norm_nonneg _)).trans_eq
      (by rw [sq,mul_left_comm])
  exact LinearMap.extendOfNorm_eq (f := r.diagonalLinear F f) hd ⟨_,hb⟩ ⟨X,hX⟩

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel
end
