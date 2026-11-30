module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Magnetization

import Mathlib.Algebra.Module.ZLattice.Summable

/-! Absolute summability of joint Schwartz tests on a fixed product lattice. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom

private def gridPoint {ι : Type*} (a : ℝ) (z : ι → ℤ) : ι → ℝ :=
  fun i => a * (z i : ℝ)

private theorem summable_gridPoint_inv_pow {ι : Type*} [Fintype ι] {a : ℝ}
    (ha : 0 < a) (k : ℕ) (hk : Fintype.card ι < k) :
    Summable fun z : ι → ℤ => ‖gridPoint a z‖⁻¹ ^ k := by
  classical
  let b := (Pi.basisFun ℝ ι).isUnitSMul (w := fun _ => a) (fun _ => ha.ne'.isUnit)
  let L := Submodule.span ℤ (Set.range b)
  let e (z : ι → ℤ) : L := ⟨gridPoint a z, by
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    use z i
    dsimp [b]
    rw [Module.Basis.repr_isUnitSMul]
    simp [gridPoint, Units.smul_def, ha.ne']⟩
  have he : Function.Injective e := by
    intro x y h
    funext i
    exact Int.cast_injective (α := ℝ)
      (mul_left_cancel₀ ha.ne' (congrArg (fun z : L => z.val i) h))
  have hdim : Module.finrank ℤ L < k := by
    rw [ZLattice.rank ℝ L, Module.finrank_fintype_fun_eq_card]
    exact hk
  have hc (z : ι → ℤ) : ‖e z‖ = ‖gridPoint a z‖ := (Submodule.norm_coe (e z)).symm
  simpa only [Function.comp_def, hc] using
    (ZLattice.summable_norm_pow_inv L k hdim).comp_injective he

/-- A joint Schwartz test has absolutely summable values on every positive-mesh cubic
product lattice. -/
theorem summable_norm_joint_latticePoint {a : ℝ} (ha : 0 < a) (n : ℕ) (f : Test 2 n) :
    Summable fun z : Fin n → Site => ‖f (fun i => latticePoint a (z i))‖ := by
  let flatten (z : Fin n → Site) (i : Fin n × Fin 3) : ℤ := z i.1 i.2
  have hflat : Function.Injective flatten := by
    intro x y h
    funext i j
    exact congrFun h (i, j)
  let k := n * 3 + 1
  have hk : Fintype.card (Fin n × Fin 3) < k := by simp [k]
  let q := SchwartzMap.seminorm ℝ k 0 f
  have hs := (summable_gridPoint_inv_pow ha k hk).comp_injective hflat
  refine Summable.of_norm_bounded_eventually (hs.mul_right q) ?_
  have hne : ∀ᶠ z : Fin n → Site in Filter.cofinite, z ≠ 0 := by
    simp [Filter.eventually_cofinite]
  filter_upwards [hne] with z hz
  have hpos : 0 < ‖gridPoint a (flatten z)‖ := by
    apply norm_pos_iff.mpr
    intro h
    apply hz
    funext i j
    have hcoord := congrFun h (i, j)
    change a * (z i j : ℝ) = 0 at hcoord
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hcoord).resolve_left ha.ne')
  have hle : ‖gridPoint a (flatten z)‖ ≤ ‖fun i => latticePoint a (z i)‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact (norm_le_pi_norm (latticePoint a (z i.1)) i.2).trans
      (norm_le_pi_norm (fun j => latticePoint a (z j)) i.1)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  change ‖f (fun i => latticePoint a (z i))‖ ≤ ‖gridPoint a (flatten z)‖⁻¹ ^ k * q
  rw [inv_pow, le_inv_mul_iff₀ (pow_pos hpos _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle k) (norm_nonneg _)).trans
    (SchwartzMap.norm_pow_mul_le_seminorm ℝ f k _)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
