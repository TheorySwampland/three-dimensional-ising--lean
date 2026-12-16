module

public import UniqueCFT.Field.GNS.Translation
import NonzeroQFT.EuclideanTranslationTest

/-! Strong continuity of GNS spacetime translations. Partial-word
translations are joint Schwartz translations with zeros in the first
block. Temperedness therefore gives continuous matrix elements, and
unitarity upgrades those weak limits on the dense domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_schwartz_shift)
open scoped Topology InnerProductSpace

variable {d n : ℕ}

/-- Shift exactly the coordinates following the first k insertions. -/
def tailShift (k : ℕ) (a : Point d) : Config d n := fun i => if i.val < k then 0 else a

theorem continuous_tailShift (k : ℕ) :
    Continuous (fun a : Point d => tailShift (n := n) k a) := by
  apply continuous_pi
  intro i
  unfold tailShift
  split <;> fun_prop

theorem moment_tailShift (W : NPointFamily d) (u v : List (Letter d)) (a : Point d) :
    moment W (u ++ v.map (shift a)) =
      W (u ++ v).length ((tensor (u ++ v)).compSubConstCLM ℝ (tailShift u.length a)) := by
  let f : Fin (u ++ v).length → Letter d :=
    fun i => shift (tailShift u.length a i) ((u ++ v).get i)
  have he : u ++ v.map (shift a) = List.ofFn f := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    rw [List.getElem_ofFn]
    simp only [f, List.get_eq_getElem, tailShift]
    by_cases h : j < u.length
    · rw [List.getElem_append_left h, List.getElem_append_left h, ite_eq_left h, shift_zero]
      rfl
    · rw [List.getElem_append_right (le_of_not_gt h), List.getElem_append_right (le_of_not_gt h),
        List.getElem_map, ite_eq_right h]
  rw [he]
  exact moment_ofFn W f _ fun x => by
    rw [SchwartzMap.compSubConstCLM_apply, tensor_apply]
    rfl

variable [NeZero d] (R : WightmanFamily d)

/-- Continuity of matrix elements on arbitrary fixed words. -/
theorem continuous_inner_translation_vector (u v : List (Letter d)) :
    Continuous fun a => ⟪vector R u, translation R a (vector R v)⟫_ℂ := by
  simp_rw [translation_vector, inner_vector, moment_tailShift]
  exact (R.axioms.tempered _).comp
    ((continuous_schwartz_shift _).comp (continuous_tailShift _))

theorem continuous_translation_vector (u : List (Letter d)) :
    Continuous fun a => translation R a (vector R u) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  have hc : Continuous (fun a => ⟪translation R b (vector R u), translation R a (vector R u)⟫_ℂ) := by
    rw [translation_vector R b]
    exact continuous_inner_translation_vector R _ _
  have hd : Continuous fun a => ‖translation R b (vector R u) - translation R a (vector R u)‖ ^ 2 := by
    simp_rw [norm_sub_sq (𝕜 := ℂ), norm_translation]
    exact (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp hc))).add continuous_const
  have hv := hd.sqrt.tendsto b
  simp only [Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero, Real.sqrt_sq le_rfl] at hv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact hv.congr fun a => norm_sub_rev _ _

/-- Strong continuity at every vector of the completed Hilbert space. -/
theorem continuous_translation (x : space R) :
    Continuous (fun a => translation R a x) :=
  Family.continuous_of_vectors (m := family R) (fun a => (shift_preserves R a).action)
    (continuous_translation_vector R) x

end UniqueCFT.GNS
end
