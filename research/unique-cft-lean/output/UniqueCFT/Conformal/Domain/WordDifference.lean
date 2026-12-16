module

public import UniqueCFT.Conformal.Domain.WordTensor

/-! A difference of two words is a telescoping sum. Only one letter
in each term is differenced. The other letters are always actual
Schwartz tests and converge jointly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom Filter
open scoped Topology InnerProductSpace

variable {d n : ℕ} [NeZero d] (R : WightmanFamily d)

/-- A field insertion at any position of a fixed word. -/
def letterInsertion (f : Fin n → Letter d) (i : Fin n) : Letter d →ₗ[ℝ] space R where
  toFun x := vector R (List.ofFn (Function.update f i x))
  map_add' x y := by
    apply (family R).eq_of_vector_inner
    intro w
    change ⟪vector R w, vector R (List.ofFn (Function.update f i (x + y)))⟫_ℂ =
      ⟪vector R w, vector R (List.ofFn (Function.update f i x)) +
        vector R (List.ofFn (Function.update f i y))⟫_ℂ
    rw [← List.ofFn_get w, inner_add_right, inner_ofFn, inner_ofFn, inner_ofFn,
      joint_update_add, SchwartzMap.conjTensorProduct_add_right, (R.axioms.linear _).map_add]
  map_smul' a x := by
    apply (family R).eq_of_vector_inner
    intro w
    change ⟪vector R w, vector R (List.ofFn (Function.update f i (a • x)))⟫_ℂ =
      ⟪vector R w, a • vector R (List.ofFn (Function.update f i x))⟫_ℂ
    rw [← List.ofFn_get w, ← Complex.coe_smul, inner_smul_right, inner_ofFn, inner_ofFn,
      joint_update_smul, SchwartzMap.conjTensorProduct_smul_right, (R.axioms.linear _).map_smul]
    rfl

theorem letterInsertion_apply (f : Fin n → Letter d) (i : Fin n) (x : Letter d) :
    letterInsertion R f i x = vector R (List.ofFn (Function.update f i x)) := rfl

section
omit [NeZero d]

def replacePrefix (f g : Fin n → Letter d) (k : ℕ) (i : Fin n) :=
  if i.val < k then g i else f i

theorem replacePrefix_zero (f g : Fin n → Letter d) : replacePrefix f g 0 = f := by
  funext i
  simp [replacePrefix]

theorem replacePrefix_all (f g : Fin n → Letter d) : replacePrefix f g n = g := by
  funext i
  simp [replacePrefix, i.isLt]

theorem replacePrefix_next (f g : Fin n → Letter d) (i : Fin n) :
    Function.update (replacePrefix f g i.val) i (g i) = replacePrefix f g (i.val + 1) := by
  funext j
  by_cases he : j = i
  · subst j
    simp [replacePrefix]
  · rw [Function.update_of_ne he]
    simp only [replacePrefix]
    split <;> split <;> first | rfl | omega

theorem replacePrefix_same (f g : Fin n → Letter d) (i : Fin n) :
    Function.update (replacePrefix f g i.val) i (f i) = replacePrefix f g i.val := by
  have he : replacePrefix f g i.val i = f i := by simp [replacePrefix]
  rw [← he, Function.update_eq_self]

end

/-- Exact finite difference before passage to the derivative. -/
theorem vector_difference (f g : Fin n → Letter d) (a : ℝ) :
    a • (vector R (List.ofFn g) - vector R (List.ofFn f)) =
      ∑ i : Fin n, vector R (List.ofFn
        (Function.update (replacePrefix f g i.val) i (a • (g i - f i)))) := by
  let X (k : ℕ) := vector R (List.ofFn (replacePrefix f g k))
  have he (i : Fin n) : vector R (List.ofFn
      (Function.update (replacePrefix f g i.val) i (a • (g i - f i)))) =
      a • (X (i.val+1) - X i.val) := by
    rw [← letterInsertion_apply, map_smul, map_sub, letterInsertion_apply, letterInsertion_apply,
      replacePrefix_next, replacePrefix_same]
  simp_rw [he]
  rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range (fun k => X (k+1) - X k),
    Finset.sum_range_sub X]
  simp only [X, replacePrefix_all, replacePrefix_zero]

omit [NeZero d]

theorem shift_tendsto (v : Point d) (f : Letter d) :
    Tendsto (fun t : ℝ => shift (t • v) f) (𝓝[≠] 0) (𝓝 f) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := (ht.smul (tendsto_shift_quotient v f)).add_const f
  rw [zero_smul, zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [smul_inv_smul₀ ht, sub_add_cancel]

theorem shifted_letter_tendsto (f : Fin n → Letter d) (v : Point d) (i : Fin n) :
    Tendsto (fun t : ℝ => Function.update (replacePrefix f (shift (t • v) ∘ f) i.val)
      i (t⁻¹ • (shift (t • v) (f i) - f i))) (𝓝[≠] 0)
      (𝓝 (Function.update f i (testDerivative v (f i)))) := by
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases he : j = i
  · subst j
    simp only [Function.update_self]
    exact tendsto_shift_quotient v (f i)
  · simp only [Function.update_of_ne he, replacePrefix, Function.comp_apply]
    split
    · exact shift_tendsto v (f j)
    · exact tendsto_const_nhds

end UniqueCFT.GNS
end
