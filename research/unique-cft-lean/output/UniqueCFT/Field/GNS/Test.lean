module

public import UniqueCFT.Field.GNS.Word
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceClosure

/-! The GNS vectors of real test words are tempered in the leading
letter. The proof is on the Hilbert quotient itself, not a choice of
Borchers representatives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped InnerProductSpace Topology

variable {X : Type*}

/-- Word pairings determine a vector of the completion. -/
theorem Family.eq_of_vector_inner (m : Family X) {x y : m.Space}
    (h : ∀ u, ⟪m.vector u, x⟫_ℂ = ⟪m.vector u, y⟫_ℂ) : x = y := by
  apply m.dense_lift.eq_of_inner_right ℂ
  intro f
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, inner_add_left, hf, hg]
  | single u c => simp only [m.lift_single, inner_smul_left, h]

variable {d : ℕ}

theorem tensor_cons (f : Letter d) (u : List (Letter d)) :
    tensor (f :: u) = (SchwartzMap.postcompCLM Complex.ofRealCLM f).prependField (tensor u) := by
  ext x
  rw [tensor_apply, SchwartzMap.prependField_apply, tensor_apply]
  change (∏ i : Fin (u.length + 1), ((f :: u).get i (x i) : ℂ)) = _
  rw [Fin.prod_univ_succ]
  rfl

variable [NeZero d] (R : WightmanFamily d)

theorem inner_cons (u v : List (Letter d)) (f : Letter d) :
    ⟪vector R u, vector R (f :: v)⟫_ℂ =
      R.W (u.length + (v.length + 1)) ((tensor u).conjTensorProduct
        ((SchwartzMap.postcompCLM Complex.ofRealCLM f).prependField (tensor v))) := by
  rw [inner_vector, moment_reverse_append]
  exact congrArg (fun g => R.W _ ((tensor u).conjTensorProduct g)) (tensor_cons f v)

/-- The vector-valued field at a fixed polynomial vector is real
linear in the inserted test. -/
def insertionLinear (u : List (Letter d)) : Letter d →ₗ[ℝ] space R where
  toFun f := vector R (f :: u)
  map_add' f g := by
    apply (family R).eq_of_vector_inner
    intro v
    change ⟪vector R v, vector R ((f + g) :: u)⟫_ℂ =
      ⟪vector R v, vector R (f :: u) + vector R (g :: u)⟫_ℂ
    rw [inner_add_right, inner_cons, inner_cons, inner_cons, map_add,
      SchwartzMap.prependField_add_left, SchwartzMap.conjTensorProduct_add_right,
      (R.axioms.linear _).map_add]
  map_smul' a f := by
    apply (family R).eq_of_vector_inner
    intro v
    change ⟪vector R v, vector R ((a • f) :: u)⟫_ℂ = ⟪vector R v, a • vector R (f :: u)⟫_ℂ
    rw [inner_smul_right_eq_smul, inner_cons, inner_cons, map_smul, ← Complex.coe_smul,
      SchwartzMap.prependField_smul_left, SchwartzMap.conjTensorProduct_smul_right,
      (R.axioms.linear _).map_smul, Complex.coe_smul]

theorem continuous_vector_cons (u : List (Letter d)) :
    Continuous (fun f : Letter d => vector R (f :: u)) := by
  have ht : Continuous (fun f : Letter d =>
      (SchwartzMap.postcompCLM Complex.ofRealCLM f).prependField (tensor u)) :=
    (SchwartzMap.prependField_continuous_left _).comp (SchwartzMap.postcompCLM _).continuous
  have hi : Continuous (fun f : Letter d => ⟪vector R (f :: u), vector R (f :: u)⟫_ℂ) := by
    have hc := (R.axioms.tempered (u.length + 1 + (u.length + 1))).comp
      (OSReconstruction.conjTensorProduct_continuous_closure.comp (ht.prodMk ht))
    refine hc.congr fun f => ?_
    rw [inner_cons]
    exact congrArg (fun t : Test d (u.length + 1) =>
      R.W _ (t.conjTensorProduct _)) (tensor_cons f u).symm
  have hn : Continuous (fun f : Letter d => ‖insertionLinear R u f‖) := by
    simp_rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    exact (Complex.continuous_re.comp hi).sqrt
  change Continuous (insertionLinear R u)
  apply continuous_iff_continuousAt.mpr
  intro f
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := (hn.comp (continuous_id.sub (continuous_const (y := f)))).tendsto f
  simpa only [Function.comp_def, Pi.sub_apply, id_eq, sub_self, map_zero, norm_zero, map_sub] using hh

/-- A field insertion as a continuous linear map in its test variable. -/
def insertion (u : List (Letter d)) : Letter d →L[ℝ] space R where
  toLinearMap := insertionLinear R u
  cont := continuous_vector_cons R u

@[simp] theorem insertion_apply (u : List (Letter d)) (f : Letter d) :
    insertion R u f = vector R (f :: u) := rfl

end UniqueCFT.GNS
end
