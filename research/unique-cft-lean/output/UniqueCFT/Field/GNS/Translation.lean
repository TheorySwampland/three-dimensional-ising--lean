module

public import UniqueCFT.Field.GNS.Wightman
public import UniqueCFT.Field.GNS.Symmetry

/-! Spacetime translations of the reconstructed field. Translation
invariance of the original distributions gives a Hilbert isometry.
Its inverse is the opposite translation, yielding unitarity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped InnerProductSpace

variable {d : ℕ}

/-- Translation by a moves the test support by a. -/
def shift (a : Point d) (f : Letter d) : Letter d := f.compSubConstCLM ℝ a

@[simp] theorem shift_apply (a : Point d) (f : Letter d) (x : Point d) :
    shift a f x = f (x-a) := rfl

@[simp] theorem shift_zero : shift (0 : Point d) = id := by
  funext f
  ext x
  simp

theorem shift_add (a b : Point d) : shift (a+b) = shift a ∘ shift b := by
  funext f
  ext x
  simp [sub_add_eq_sub_sub]

/-- The relabeled moment can be evaluated on the original length,
without dependent casts of joint test functions. -/
theorem moment_map (W : NPointFamily d) (u : List (Letter d)) (σ : Letter d → Letter d)
    (g : Test d u.length) (hg : ∀ x, g x = ∏ i, (σ (u.get i) (x i) : ℂ)) :
    moment W (u.map σ) = W u.length g := by
  have he : u.map σ = List.ofFn (fun i => σ (u.get i)) := by
    change _ = List.ofFn (σ ∘ u.get)
    rw [← List.map_ofFn, List.ofFn_get]
  rw [he]
  exact moment_ofFn _ _ _ hg

/-- A uniform test translation is a joint translation on the product. -/
theorem moment_shift (W : NPointFamily d) (u : List (Letter d)) (a : Point d) :
    moment W (u.map (shift a)) =
      W u.length ((tensor u).compSubConstCLM ℝ (fun _ => a)) :=
  moment_map W u _ _ fun x => by rw [SchwartzMap.compSubConstCLM_apply, tensor_apply]; rfl

variable [NeZero d] (R : WightmanFamily d)

theorem shift_preserves (a : Point d) : (family R).Preserves (shift a) := by
  intro u
  change moment R.W (u.map (shift a)) = moment R.W u
  rw [moment_shift, moment]
  exact (R.axioms.invariant.1 _ (-a) _ _ fun x => by
    rw [SchwartzMap.compSubConstCLM_apply]
    exact congrArg (tensor u) (funext fun i => sub_eq_add_neg (x i) a)).symm

/-- The bounded operator on the full Hilbert space. -/
def translation (a : Point d) : space R →L[ℂ] space R :=
  (shift_preserves R a).action.toContinuousLinearMap

theorem translation_vector (a : Point d) (u : List (Letter d)) :
    translation R a (vector R u) = vector R (u.map (shift a)) :=
  (shift_preserves R a).action_vector u

theorem translation_vacuum (a : Point d) :
    translation R a (vacuum R) = vacuum R := translation_vector R a []

theorem translation_zero : translation R 0 = 1 := by
  apply Family.ext_on_vectors
  intro u
  change translation R 0 (vector R u) = vector R u
  rw [translation_vector, shift_zero, List.map_id]

theorem translation_add (a b : Point d) :
    translation R (a+b) = (translation R a).comp (translation R b) := by
  apply Family.ext_on_vectors
  intro u
  change translation R (a+b) (vector R u) = translation R a (translation R b (vector R u))
  rw [translation_vector, translation_vector, translation_vector, List.map_map, shift_add]

theorem norm_translation (a : Point d) (x : space R) :
    ‖translation R a x‖ = ‖x‖ := (shift_preserves R a).action.norm_map x

theorem inner_translation (a : Point d) (x y : space R) :
    ⟪translation R a x, translation R a y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (shift_preserves R a).action.inner_map_map x y

theorem adjoint_translation (a : Point d) : (translation R a).adjoint = translation R (-a) := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, ← inner_translation R a (translation R (-a) x) y,
    ← ContinuousLinearMap.comp_apply, ← translation_add, add_neg_cancel, translation_zero]
  rfl

theorem translation_unitary_left (a : Point d) :
    (translation R a).adjoint.comp (translation R a) = 1 := by
  rw [adjoint_translation, ← translation_add, neg_add_cancel, translation_zero]

theorem translation_unitary_right (a : Point d) :
    (translation R a).comp (translation R a).adjoint = 1 := by
  rw [adjoint_translation, ← translation_add, add_neg_cancel, translation_zero]

end UniqueCFT.GNS
end
