module

public import UniqueCFT.Lattice.Collision.Cost
public import UniqueCFT.Lattice.Collision.Exterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Physical signals on the even grid

The grid sampler takes values in the whole lattice. A read outside the
finite domain is extended by zero. The extension matters when unused
positions are allowed to vary outside the integration domain during a
conditional prediction.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Contact Mixing Observation.Collision

variable {X B : Type*} {ν : CriticalState} {R : ℝ} {D : Finset Site}
    {r : X → Site} {e : Site}

/-- Magnetic units, physical difference quotient, and reference pair. -/
def signals (ν : CriticalState) (D : Finset Site) (R : ℝ) (r : X → Site) (e : Site) :
    Signals (↥D → Bool) X where
  ξ σ x := unit ν R * spinAt D (r x) σ
  delta σ x := slope ν R * step D (r x) e σ
  pair x y := slope ν R * unit ν R * reference D (r x) (r y) e

theorem signals_skew (ν : CriticalState) (D : Finset Site) (R : ℝ) (r : X → Site)
    (e : Site) (x y : X) :
    (signals ν D R r e).pair x y = -(signals ν D R r e).pair y x := by
  simp only [signals]
  rw [reference_skew, mul_neg]

theorem signals_eq_shift [AddCommGroup X] (ν : CriticalState) (D : Finset Site)
    (hR : 0 < R) {u : X} (h : ∀ x, r (x + u) = r x + e) :
    signals ν D R r e = Signals.of_shift (signals ν D R r e).ξ (2 / R) u
      (signals ν D R r e).pair := by
  have h' (x) : r (x - u) = r x - e := by
    rw [eq_sub_iff_add_eq, ← h, sub_add_cancel]
  have he : (signals ν D R r e).delta = fun σ x =>
      ((signals ν D R r e).ξ σ (x + u) - (signals ν D R r e).ξ σ (x - u)) / (2 * (2 / R)) := by
    funext σ x
    simp only [signals, step, slope, h, h']
    field_simp
    ring
  exact congrArg (fun f => Signals.mk (signals ν D R r e).ξ f (signals ν D R r e).pair) he

theorem signals_pair (ν : CriticalState) (D : Finset Site) (R : ℝ) (r : X → Site)
    (e : Site) (x y : X) :
    (signals ν D R r e).centeredPair x y =
      fun σ => (slope ν R * unit ν R) * centered D (r x) (r y) e σ := by
  funext σ
  simp only [Signals.centeredPair, signals, centered, step, pairStep]
  ring

variable [PseudoMetricSpace X]

theorem signals_centered_triple (ν : CriticalState) (D : Finset Site) (R : ℝ)
    (r : X → Site) (e : Site) {g : Geometry} {y : Fin 3 → X} (h : g.isolated y 0 1) :
    (signals ν D R r e).triple g y = fun σ =>
      (slope ν R * unit ν R ^ 2) * centeredTriple D (r (y 0)) (r (y 1)) (r (y 2)) e σ := by
  funext σ
  rw [Signals.triple, ite_eq_left h, signals_pair]
  simp only [signals, centeredTriple]
  ring

theorem signals_raw_triple (ν : CriticalState) (D : Finset Site) (R : ℝ)
    (r : X → Site) (e : Site) {g : Geometry} {y : Fin 3 → X} (h : ¬g.isolated y 0 1) :
    (signals ν D R r e).triple g y = fun σ =>
      (slope ν R * unit ν R ^ 2) * rawTriple D (r (y 0)) (r (y 1)) (r (y 2)) e σ := by
  funext σ
  rw [Signals.triple, ite_eq_right h]
  simp only [signals, rawTriple, step, pairStep]
  ring

variable [NormedAddCommGroup B] [InnerProductSpace ℝ B] {a : ↥D → B}
    {x : X} {w : ℝ} {o : Site} {t : ℕ}

/-- A complete unobserved lattice box disjoint from all remaining labels
outside a designated hole in physical coordinates. -/
structure FreeBox (a : ↥D → B) (r : X → Site) (x : X) (w : ℝ) (o : Site) (t : ℕ) : Prop where
  full : translate o (box t) ⊆ D
  silent : Silent a o t
  far : ∀ y, w ≤ dist x y → t ≤ latticeRadius (r y - o)

omit [InnerProductSpace ℝ B] in
theorem FreeBox.outside (h : FreeBox a r x w o t) (ν : CriticalState) (R : ℝ) (e : Site) :
    ReadsOutside (signals ν D R r e).ξ x w o t := by
  intro y hy σ τ hστ
  by_cases hd : r y ∈ D
  · simp only [signals, spinAt_mem hd, hστ ⟨r y, hd⟩ (mem_outside.mpr (h.far y hy))]
  · simp [signals, spinAt, hd]

theorem FreeBox.prediction (h : FreeBox a r x w o t) (ν : CriticalState) (R : ℝ) (e : Site)
    {F : Test D} {M : ℝ} (hf : SpinLocal (inside D o t) F)
    (hF : ∀ σ, |predict D o t F σ| ≤ M) :
    Prediction (Overlap.exteriorPrior a) (signals ν D R r e).ξ x w F M :=
  prediction_of_boundary h.silent (h.outside ν R e) hf hF

end UniqueCFT.Lattice.Collision
end
