module

public import UniqueCFT.Geometry.Pulse.Develop
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global spacelike graphs

A uniform estimate comparing time differences to the Minkowski
separation gives a strict Lipschitz bound after spatial projection.
The real-valued Lipschitz extension then preserves this strict bound
on the whole plane.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set
open scoped NNReal

/-- A global graph in ordinary spacetime coordinates. -/
structure Slice where
  height : ℂ → ℝ
  speed : ℝ≥0
  strict : speed < 1
  lip : LipschitzWith speed height

namespace Slice

variable (f : Slice) {p q : Point}

def graph : Set Point := {p | f.height (position p) = time p}

theorem separate (hp : p ∈ f.graph) (hq : q ∈ f.graph) (hne : p ≠ q) :
    spacelike p q := by
  change f.height (position p) = time p at hp
  change f.height (position q) = time q at hq
  have h : position p ≠ position q := by
    intro he
    have ht := hp.symm.trans ((congrArg f.height he).trans hq)
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp only [time, position] at ht hr hi
    exact hne (Prod.ext (by linarith) (Prod.ext hr (by linarith)))
  rw [spacelike_dist, ← hp, ← hq, ← Real.dist_eq]
  exact (f.lip.dist_le_mul _ _).trans_lt (mul_lt_of_lt_one_left (dist_pos.mpr h)
    (show (f.speed : ℝ) < 1 from f.strict))

theorem extend {E : Set Point} {C : ℝ≥0} (hc : C < 1)
    (h : ∀ p ∈ E, ∀ q ∈ E, dist (time p) (time q) ≤ C * dist (position p) (position q)) :
    ∃ f : Slice, E ⊆ f.graph := by
  classical
  let u (z : ℂ) : ℝ := if hz : z ∈ position '' E then time hz.choose else 0
  have he {p : Point} (hp : p ∈ E) : u (position p) = time p := by
    have hz : position p ∈ position '' E := mem_image_of_mem _ hp
    rw [show u (position p) = time hz.choose from dite_eq_left hz]
    have hv := h hz.choose hz.choose_spec.1 p hp
    rw [hz.choose_spec.2, dist_self, mul_zero] at hv
    exact dist_le_zero.mp hv
  have hl : LipschitzOnWith C u (position '' E) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    rw [he hp, he hq]
    exact h _ hp _ hq
  obtain ⟨g,hg,hu⟩ := hl.extend_real
  exact ⟨⟨g,C,hc,hg⟩, fun _ hp => (hu (mem_image_of_mem _ hp)).symm.trans (he hp)⟩

theorem minkowski {E : Set Point} {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ p ∈ E, ∀ q ∈ E, (time p - time q) ^ 2 ≤ K *
      ((p.1 - q.1) * (p.2.2 - q.2.2) + (p.2.1 - q.2.1) ^ 2)) :
    ∃ f : Slice, E ⊆ f.graph := by
  have hk' : 0 < K + 1 := by linarith
  have hd := div_nonneg hk hk'.le
  let C : ℝ≥0 := ⟨Real.sqrt (K / (K+1)), Real.sqrt_nonneg _⟩
  have hc : C < 1 := by
    change Real.sqrt (K / (K+1)) < 1
    rw [Real.sqrt_lt' one_pos, div_lt_iff₀ hk']
    linarith
  refine extend hc ?_
  intro p hp q hq
  have he : dist (position p) (position q) ^ 2 = (time p - time q) ^ 2 +
      ((p.1 - q.1) * (p.2.2 - q.2.2) + (p.2.1 - q.2.1) ^ 2) := by
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, position, time]
    ring
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg C.coe_nonneg dist_nonneg),
    Real.dist_eq, sq_abs, mul_pow, show (C : ℝ)^2 = K / (K+1) from Real.sq_sqrt hd,
    div_mul_eq_mul_div, le_div_iff₀ hk', he]
  linarith only [h _ hp _ hq]

end Slice
end UniqueCFT.Geometry.Pulse
end
