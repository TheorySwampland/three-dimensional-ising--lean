module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Magnetization

import Mathlib.Algebra.Module.ZLattice.Summable

/-! Summable bounds for the signed lattice Dirac masses. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom

private theorem latticePoint_injective {a : ℝ} (ha : 0 < a) :
    Function.Injective (latticePoint a) := by
  intro x y hxy
  funext i
  exact Int.cast_injective (α := ℝ) (mul_left_cancel₀ ha.ne' (congrFun hxy i))

/-- The inverse fourth powers of the norms of the cubic lattice points are summable
at every positive mesh. -/
theorem summable_latticePoint_inv_pow {a : ℝ} (ha : 0 < a) :
    Summable fun x : Site => ‖latticePoint a x‖⁻¹ ^ 4 := by
  let b := (Pi.basisFun ℝ (Fin 3)).isUnitSMul (w := fun _ => a) (fun _ => ha.ne'.isUnit)
  let L := Submodule.span ℤ (Set.range b)
  let e (x : Site) : L := ⟨latticePoint a x, by
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    use x i
    dsimp [b]
    rw [Module.Basis.repr_isUnitSMul]
    simp [latticePoint, Units.smul_def, ha.ne']⟩
  have he : Function.Injective e := by
    intro x y h
    apply latticePoint_injective ha
    exact congrArg (fun z : L => z.val) h
  have hdim : Module.finrank ℤ L = 3 := by
    rw [ZLattice.rank ℝ L, Module.finrank_fintype_fun_eq_card]
    simp
  have hc (x : Site) : ‖e x‖ = ‖latticePoint a x‖ := (Submodule.norm_coe (e x)).symm
  simpa only [Function.comp_def, hc] using
    (ZLattice.summable_norm_pow_inv L 4 (by omega)).comp_injective he

/-- The signed Dirac evaluations at a fixed positive mesh admit one summable envelope
over the sites, uniform in the configuration and controlled by a continuous Schwartz seminorm. -/
theorem exists_spinAtom_bound {a : ℝ} (ha : 0 < a) :
    ∃ (w : Site → ℝ) (p : Seminorm ℝ RealTest),
      Summable w ∧ Continuous p ∧ (∀ x, 0 ≤ w x) ∧
      ∀ σ x (f : RealTest), ‖spinAtom a σ x f‖ ≤ w x * p f := by
  classical
  let q₀ : Seminorm ℝ RealTest := SchwartzMap.seminorm ℝ 0 0
  let q₄ : Seminorm ℝ RealTest := SchwartzMap.seminorm ℝ 4 0
  let w₀ (x : Site) := Function.update (fun y : Site => ‖latticePoint a y‖⁻¹ ^ 4) 0 1 x
  refine ⟨fun x => a ^ 3 * w₀ x, q₀ + q₄,
    ((summable_latticePoint_inv_pow ha).update 0 1).mul_left _, ?_, ?_, ?_⟩
  · have h := (schwartz_withSeminorms ℝ (Point 2) ℝ).continuous_seminorm
    exact (h (0, 0)).add (h (4, 0))
  · intro x
    by_cases hx : x = 0
    · simp [w₀, Function.update, hx, ha.le]
    · simp only [w₀, Function.update_of_ne hx]
      positivity
  · intro σ x f
    have hs : ‖spinValue σ x‖ = 1 := by unfold spinValue; split <;> norm_num
    have hnorm : ‖spinAtom a σ x f‖ = a ^ 3 * ‖f (latticePoint a x)‖ := by
      change ‖(a ^ 3 * spinValue σ x) • f (latticePoint a x)‖ = _
      rw [norm_smul, norm_mul, hs, mul_one, norm_pow, Real.norm_of_nonneg ha.le]
    rw [hnorm, add_apply, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hx : x = 0
    · subst x
      simp only [w₀, Function.update_self, one_mul]
      exact (SchwartzMap.norm_le_seminorm ℝ f _).trans (le_add_of_nonneg_right (apply_nonneg q₄ f))
    · have hn : 0 < ‖latticePoint a x‖ := by
        apply norm_pos_iff.mpr
        intro hz
        apply hx
        apply latticePoint_injective ha
        have hz₀ : latticePoint a 0 = 0 := by
          funext i
          change a * ((0 : ℤ) : ℝ) = 0
          simp
        exact hz.trans hz₀.symm
      simp only [w₀, Function.update_of_ne hx]
      rw [inv_pow, le_inv_mul_iff₀ (pow_pos hn _)]
      exact (SchwartzMap.norm_pow_mul_le_seminorm ℝ f 4 _).trans
        (le_add_of_nonneg_left (apply_nonneg q₀ f))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
