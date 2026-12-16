module

public import UniqueCFT.Observation.Collision.Box
import Mathlib.Tactic.Linarith

/-!
# The subtraction test is local on each branch

For isolated triples the nearest third label witnesses the second
point's separation. Every other label is at least the prescribed
multiple of the triple span from the first point. Thus the decision
to subtract the two-point derivative can be made from the fixed
positions alone.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

variable {n N m : ℕ} {b : Branch N} {l : Fin 4 → Fin n}

namespace Branch

/-- Second removed coordinate, or the first when no second is removed. -/
def partner : (b : Branch N) → Fin b.removed
  | .single | .crowdedSingle _ => (0 : Fin 1)
  | .cancellation _ | .pair _ | .crowdedPair _ _ => (1 : Fin 2)
  | .triple _ _ | .crowdedTriple _ _ _ => (1 : Fin 3)

theorem correction_partner (h : b.correction) : b.fixed l b.partner = l 1 := by
  cases b <;> first | rfl | exact h.elim

end Branch

namespace Geometry

variable {X : Type*} [PseudoMetricSpace X] {x : Fin n → X} {i j k q : Fin n}
    {g : Geometry}

theorem isolated_comp {f : Fin m → Fin n} (hf : Function.Injective f) {a u : Fin m}
    (h : g.isolated x (f a) (f u)) : g.isolated (x ∘ f) a u :=
  ⟨fun he => h.1 (congrArg f he), h.2.1, fun v ha hu =>
    h.2.2 (f v) (hf.ne ha) (hf.ne hu)⟩

private theorem triple_isolated (h : g.cluster x i j k)
    (hq : ∀ q, q ≠ i → q ≠ j → q ≠ k → g.A * span x i j k ≤ dist (x i) (x q))
    (hk : g.A * dist (x i) (x j) < dist (x i) (x k) ∧
      g.A * dist (x i) (x j) < dist (x j) (x k)) : g.isolated x i j := by
  refine ⟨h.1.1, h.2.1, fun q hi hj => ⟨?_, hk.2.trans_le (h.2.2.1.2.2 q hi hj)⟩⟩
  by_cases he : q = k
  · subst q; exact hk.1
  · have h₀ : dist (x i) (x j) < dist (x j) (x k) :=
      (le_mul_of_one_le_left dist_nonneg (show 1 ≤ g.A by linarith [g.large])).trans_lt hk.2
    exact (mul_lt_mul_of_pos_left (h₀.trans_le (le_max_right _ _)) g.A_pos).trans_le
      (hq q hi hj he)

theorem isolated_fixed_iff (h : g.legal x (l 0) (l 1) (l 2) (l 3) b) :
    g.isolated x (l 0) (b.fixed l b.partner) ↔
      g.isolated (x ∘ b.fixed l) b.anchor b.partner := by
  constructor
  · intro hp
    apply isolated_comp (distinct_of_legal (l := l) h).inj
    simpa only [Branch.fixed_anchor] using hp
  intro hp
  cases b with
  | single | crowdedSingle => exact (hp.1 rfl).elim
  | cancellation => exact h.1
  | pair => exact h.1
  | crowdedPair => exact h.2.2.1
  | triple =>
    refine triple_isolated h.1 (fun q hi hj hk =>
      (g.span_small h.1.2.1 h.1.2.2.2).le.trans (h.2.1 q hi hj hk)) ?_
    exact hp.2.2 (2 : Fin 3) (show (2 : Fin 3) ≠ 0 by decide)
      (show (2 : Fin 3) ≠ 1 by decide)
  | crowdedTriple =>
    refine triple_isolated h.1 (fun q hi hj hk =>
      h.2.2.1.trans (h.2.1.2.2.2 q hi hj hk)) ?_
    exact hp.2.2 (2 : Fin 3) (show (2 : Fin 3) ≠ 0 by decide)
      (show (2 : Fin 3) ≠ 1 by decide)

theorem isolated_partner (h : g.legal x (l 0) (l 1) (l 2) (l 3) b)
    (hq : g.isolated x (l 0) q) : q = b.fixed l b.partner := by
  cases b with
  | single => exact (h q hq.1 hq.2.1).elim
  | cancellation | pair => exact (g.isolated_unique hq (g.isolated_nearest h.1)).symm
  | crowdedSingle =>
    have he := g.isolated_unique hq h.1.1
    exact (h.2.2.1 (he.symm ▸ hq)).elim
  | crowdedPair | triple | crowdedTriple => exact (g.isolated_unique hq h.1.1).symm

/-- Replace the sum of all counterterms by its unique possible term. -/
theorem sum_subtract (h : g.legal x (l 0) (l 1) (l 2) (l 3) b)
    (K : Fin n → Fin n → ℝ) :
    ∑ j, g.subtract x K (l 0) j = g.subtract x K (l 0) (b.fixed l b.partner) := by
  apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
  intro q _ hq
  exact ite_eq_right (fun he => hq (isolated_partner (l := l) h he))

end Geometry
end UniqueCFT.Observation.Collision
end
