module

public import UniqueCFT.Entropy.StatePrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Purity of a mixing square-root state

Once both component diagonals are scalar multiples of the spin law,
compatibility gives the same upper bounds on all entry norms. Equality
in their sum forces every entry to be real and to attain its bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory Filter
open scoped ComplexOrder

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {ν : ProbabilityMeasure (ι → Bool)}

/-- The canonical overlap dominates every compatible complex positive family
with the given diagonal, even for a law without mixing. -/
theorem PositiveNet.norm_le_localState (F : PositiveNet ι) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ {t} (z : Pattern t), F.diag z = c * weight ν z) (x y : Pattern s) :
    ‖F.density s x y‖ ≤ c * localState ν s x y := by
  apply ge_of_tendsto ((tendsto_reduction_apply ν x y).const_mul c)
  refine Eventually.of_forall fun v => ?_
  have he : Disjoint s (v \ s) := disjoint_sdiff_self_right
  rw [F.marginal he rfl, reduction_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  refine (F.norm_le _ _).trans_eq ?_
  rw [hd, hd, weight_join, weight_join, Real.sqrt_mul hc, Real.sqrt_mul hc,
    mul_mul_mul_comm, Real.mul_self_sqrt hc]
  rfl

namespace Decomposition

variable {F G : PositiveNet ι} (h : Decomposition ν F G)
include h

theorem norm_le_mul (hm : FarMixing ν) (x y : Pattern s) :
    ‖F.density s x y‖ ≤ F.mass * localState ν s x y :=
  F.norm_le_localState F.mass_nonneg (fun _ => h.diag_eq_mul hm _) x y

theorem density_eq_mul (hm : FarMixing ν) (x y : Pattern s) :
    F.density s x y = ((F.mass * localState ν s x y : ℝ) : ℂ) := by
  have hu := h.norm_le_mul hm x y
  have hv := (Complex.re_le_norm _).trans (h.swap.norm_le_mul hm x y)
  have hlow : F.mass * localState ν s x y ≤ (F.density s x y).re := by
    linarith only [hv, h.re_add x y, congrArg (fun c => c * localState ν s x y) h.mass_add]
  have hnorm : (F.density s x y).re = ‖F.density s x y‖ :=
    le_antisymm (Complex.re_le_norm _) (hu.trans hlow)
  exact Complex.ext (le_antisymm (hnorm.le.trans hu) hlow)
    (Complex.nonneg_iff.mp (Complex.re_eq_norm.mp hnorm)).2.symm

end Decomposition

/-- Uniform relative mixing of all distant finite records implies purity
against arbitrary complex positive splittings of the infinite state. -/
theorem FarMixing.pureState (hm : FarMixing ν) : PureState ν :=
  fun F _ h => ⟨F.mass, F.mass_nonneg, h.mass_le, fun _ x y => h.density_eq_mul hm x y⟩

/-- The order-interval form of purity allows a single dominated family as input. -/
theorem PureState.dominated (hp : PureState ν) (F : PositiveNet ι)
    (hle : ∀ s, ((squareRootNet ν).density s - F.density s).PosSemidef) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ s (x y : Pattern s),
      F.density s x y = ((c * localState ν s x y : ℝ) : ℂ) := by
  let G : PositiveNet ι := {
    density := fun s => (squareRootNet ν).density s - F.density s
    positive := hle
    marginal := by
      intro s t u h hu x y
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib]
      rw [(squareRootNet ν).marginal h hu, F.marginal h hu] }
  refine hp F G fun s x y => ?_
  exact add_sub_cancel _ _

end UniqueCFT.Entropy
end
