module

public import UniqueCFT.Field.GNS.Derivative
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceClosure

/-! A joint real Schwartz tensor for a word of fixed arity. Temperedness
and joint continuity of tensor products give strong continuity of the
word vector in all its letters at once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped InnerProductSpace Topology ComplexConjugate

variable {d n m : ℕ}

def joint (f : Fin n → Letter d) : Test d n :=
  SchwartzMap.productTensor (SchwartzMap.postcompCLM Complex.ofRealCLM ∘ f)

theorem joint_apply (f : Fin n → Letter d) (x : Config d n) :
    joint f x = ∏ i, (f i (x i) : ℂ) := by
  rw [joint, SchwartzMap.productTensor_apply]
  rfl

theorem continuous_joint : Continuous (joint (d := d) (n := n)) :=
  SchwartzMap.productTensor_continuous.comp (continuous_pi fun i =>
    (SchwartzMap.postcompCLM _).continuous.comp (continuous_apply i))

theorem joint_update_add (f : Fin n → Letter d) (i : Fin n) (u v : Letter d) :
    joint (Function.update f i (u + v)) =
      joint (Function.update f i u) + joint (Function.update f i v) := by
  simp only [joint, Function.comp_update, map_add, SchwartzMap.productTensor_update_add]

theorem joint_update_smul (f : Fin n → Letter d) (i : Fin n) (c : ℝ) (u : Letter d) :
    joint (Function.update f i (c • u)) = (c : ℂ) • joint (Function.update f i u) := by
  simp only [joint, Function.comp_update, map_smul]
  rw [← Complex.coe_smul, SchwartzMap.productTensor_update_smul]

theorem reverse_ofFn {α : Type*} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  congr 1
  ext
  simp [Fin.val_rev]
  omega

variable [NeZero d] (R : WightmanFamily d)

/-- Express the inner product at the given arity without a cast
through the length of an intermediate list. -/
theorem inner_ofFn (f : Fin n → Letter d) (g : Fin m → Letter d) :
    ⟪vector R (List.ofFn f), vector R (List.ofFn g)⟫_ℂ =
      R.W (n + m) ((joint f).conjTensorProduct (joint g)) := by
  rw [inner_vector, reverse_ofFn, ← List.ofFn_fin_append]
  apply moment_ofFn
  intro x
  rw [SchwartzMap.conjTensorProduct_apply, joint_apply, joint_apply, map_prod,
    Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Complex.conj_ofReal]
  congr 1
  rw [← Equiv.prod_comp Fin.revPerm]
  simp only [splitFirst, Fin.revPerm_apply, Fin.rev_rev]

theorem continuous_inner_ofFn :
    Continuous (fun p : (Fin n → Letter d) × (Fin m → Letter d) =>
      ⟪vector R (List.ofFn p.1), vector R (List.ofFn p.2)⟫_ℂ) := by
  simp_rw [inner_ofFn]
  exact (R.axioms.tempered _).comp (OSReconstruction.conjTensorProduct_continuous_closure.comp
    ((continuous_joint.comp continuous_fst).prodMk (continuous_joint.comp continuous_snd)))

theorem continuous_vector_ofFn :
    Continuous (fun f : Fin n → Letter d => vector R (List.ofFn f)) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  have hn : Continuous (fun f : Fin n → Letter d =>
      ‖vector R (List.ofFn f) - vector R (List.ofFn g)‖ ^ 2) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have h₁ := (continuous_inner_ofFn R (n := n) (m := n)).comp
      (continuous_id.prodMk continuous_id)
    have h₂ := (continuous_inner_ofFn R (n := n) (m := n)).comp
      (continuous_id.prodMk (continuous_const (y := g)))
    exact ((Complex.continuous_re.comp h₁).sub
      (continuous_const.mul (Complex.continuous_re.comp h₂))).add continuous_const
  have h := hn.sqrt.tendsto g
  simp only [Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero, Real.sqrt_sq le_rfl] at h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr h

end UniqueCFT.GNS
end
