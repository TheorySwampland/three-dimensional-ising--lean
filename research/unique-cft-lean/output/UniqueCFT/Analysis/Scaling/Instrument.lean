module

public import UniqueCFT.Analysis.Scaling.Kernel
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Tactic.Ring

/-!
# Removing changes of the local measuring rule

The parameters of a measuring rule need no linear structure. The
derivative transports their images. A common contraction of the
parameter bound yields pointwise decay throughout the closed span.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Scaling

open Set Filter
open scoped Topology

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {I : D → E} {C : D → D} {p : D → ℝ} {B ρ : ℝ}

def instrumentSpace (I : D → E) : Submodule ℝ E :=
  (Submodule.span ℝ (Set.range I)).topologicalClosure

instance instrumentSpace_closed (I : D → E) : IsClosed (instrumentSpace I : Set E) :=
  Submodule.isClosed_topologicalClosure _

def instrument (I : D → E) : E →L[ℝ] E ⧸ instrumentSpace I :=
  (instrumentSpace I).mkQL

theorem instrument_eq_zero (x : E) : instrument I x = 0 ↔ x ∈ instrumentSpace I :=
  Submodule.Quotient.mk_eq_zero _

@[simp] theorem instrument_apply (I : D → E) (d : D) : instrument I (I d) = 0 :=
  (instrument_eq_zero _).mpr ((Submodule.le_topologicalClosure _)
    (Submodule.subset_span (mem_range_self d)))

theorem instrument_invariant (hI : ∀ d, A (I d) = I (C d)) :
    ∀ x, instrument I x = 0 → instrument I (A x) = 0 := by
  have hs : Submodule.span ℝ (Set.range I) ≤ ((instrument I).comp A).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨d,rfl⟩
    change instrument I (A (I d)) = 0
    rw [hI,instrument_apply]
  exact fun x hx => Submodule.topologicalClosure_minimal _ hs
    ((instrument I).comp A).isClosed_ker ((instrument_eq_zero x).mp hx)

private theorem geometric_span
    (hg : ∀ d, I d ∈ geometric A ρ) {x : E}
    (hx : x ∈ Submodule.span ℝ (Set.range I)) : x ∈ geometric A ρ := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨d,rfl⟩ := hy; exact hg d
  | zero => exact ⟨0,le_rfl,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨K,hK,hx⟩ := hx
    obtain ⟨L,hL,hy⟩ := hy
    refine ⟨K+L,add_nonneg hK hL,fun n => ?_⟩
    rw [map_add,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hx n) (hy n))
  | smul c x _ hx =>
    obtain ⟨K,hK,hx⟩ := hx
    refine ⟨‖c‖*K,mul_nonneg (norm_nonneg _) hK,fun n => ?_⟩
    rw [map_smul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hx n) (norm_nonneg _)

theorem instrument_decay (hA : IsCompactOperator A)
    (hB : 0 ≤ B) (hp : 0 ≤ ρ) (hr : ρ < 1)
    (hb : ∀ d, ‖I d‖ ≤ B * p d) (hc : ∀ d, p (C d) ≤ ρ * p d)
    (hI : ∀ d, A (I d) = I (C d)) :
    ∀ x, instrument I x = 0 → Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 0) := by
  have h (n : ℕ) (d : D) : ‖(A^n) (I d)‖ ≤ ρ^n * (B * p d) := by
    induction n generalizing d with
    | zero => simpa only [pow_zero,one_mul,one_apply_eq_self] using hb d
    | succ n ih =>
      rw [pow_succ,mul_apply_eq_comp,hI,pow_succ]
      exact (ih (C d)).trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hc d) hB) (pow_nonneg hp n)).trans_eq (by ring))
  have hg (d : D) : I d ∈ geometric A ρ := ⟨_,(norm_nonneg _).trans (hb d),fun n => h n d⟩
  apply kernel_decay hA hp hr (instrument_invariant hI)
  intro x hx
  refine closure_mono (s := (Submodule.span ℝ (Set.range I) : Set E)) ?_
    ((instrument_eq_zero x).mp hx)
  exact fun y hy => ⟨geometric_span hg hy,(instrument_eq_zero y).mpr
    (Submodule.le_topologicalClosure _ hy)⟩

end UniqueCFT.Scaling
end
