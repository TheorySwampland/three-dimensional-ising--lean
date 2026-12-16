module

public import UniqueCFT.Analysis.Rigidity.Ward.Equation
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Abel

/-! Differentiation of the marked slots in the underlying real vector
space. The identities are pointwise on the separated region and do
not require a global extension across collisions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config place)

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Slots (K : Kernel ι E V) (x : Config ι) : Prop where
  add : ∀ (v : ι → E) (i : ι) y z, K x (Function.update v i (y+z)) =
    K x (Function.update v i y) + K x (Function.update v i z)
  smul : ∀ (v : ι → E) (i : ι) (c : ℝ) y, K x (Function.update v i (c • y)) =
    c • K x (Function.update v i y)

structure Joint (K : Kernel ι E V) (x : Config ι) : Prop extends Slots K x where
  diff : ∀ v, DifferentiableAt ℝ (Function.uncurry K) (x,v)

variable {K : Kernel ι E V} {x : Config ι}

omit [Fintype ι] in
theorem Slots.affine (h : Slots K x) (v : ι → E) (i : ι) (c : ℝ) (y : E) :
    K x (v + c • (Pi.single i y : ι → E)) = K x v + c • K x (Function.update v i y) := by
  have he : v + c • (Pi.single i y : ι → E) = Function.update v i (v i+c • y) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [he,h.add,h.smul,Function.update_eq_self]

omit [Fintype ι] in
theorem Slots.zero (h : Slots K x) (v : ι → E) (i : ι) :
    K x (Function.update v i 0) = 0 := by
  simpa using h.smul v i 0 (v i)

omit [Fintype ι] in
theorem Slots.sub (h : Slots K x) (v : ι → E) (i : ι) (y z : E) :
    K x (Function.update v i (y-z)) =
      K x (Function.update v i y) - K x (Function.update v i z) := by
  have he := h.add v i (y-z) z
  rw [sub_add_cancel] at he
  exact eq_sub_of_add_eq he.symm

theorem Joint.deriv_slot (h : Joint K x) (v : ι → E) (i : ι) (y : E) :
    fderiv ℝ (Function.uncurry K) (x,v) (0,Pi.single i y) = K x (Function.update v i y) := by
  let w : Config ι × (ι → E) := (0,Pi.single i y)
  have hf := ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (x,v)
  rw [one_smul] at hf
  have ht := (h.diff v).hasFDerivAt.comp_hasDerivAt_of_eq 0 hf (by simp)
  have hd := ((hasDerivAt_id' (0:ℝ)).smul_const (K x (Function.update v i y))).const_add (K x v)
  rw [one_smul] at hd
  refine ht.unique (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  change K (x+t • (0:Config ι)) (v+t • (Pi.single i y : ι → E)) = _
  rw [smul_zero,add_zero,h.toSlots.affine]

theorem Joint.deriv_slots (h : Joint K x) (v w : ι → E) :
    fderiv ℝ (Function.uncurry K) (x,v) (0,w) =
      ∑ i, K x (Function.update v i (w i)) := by
  have he : ((0:Config ι),w) = ∑ i : ι, ((0:Config ι),Pi.single i (w i)) := by
    apply Prod.ext
    · rw [Prod.fst_sum]; simp
    · rw [Prod.snd_sum]; exact (Finset.univ_sum_single w).symm
  rw [he,map_sum]
  exact Finset.sum_congr rfl fun i _ => h.deriv_slot v i _

theorem Joint.deriv_motion (h : Joint K x) {D : E →L[ℝ] E} {Y : Velocity}
    (hk : Holds Y D K x) (v : ι → E) :
    fderiv ℝ (Function.uncurry K) (x,v) (Y.motion x,0) = drive Y D K x v := by
  let w : Config ι × (ι → E) := (Y.motion x,0)
  have hf := ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (x,v)
  rw [one_smul] at hf
  have ht := (h.diff v).hasFDerivAt.comp_hasDerivAt_of_eq 0 hf (by simp)
  refine ht.unique ((hk v).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  change K (x+t • Y.motion x) (v+t • (0:ι → E)) = K (x+t • Y.motion x) v
  rw [smul_zero,add_zero]

end UniqueCFT.Rigidity.Ward
end
