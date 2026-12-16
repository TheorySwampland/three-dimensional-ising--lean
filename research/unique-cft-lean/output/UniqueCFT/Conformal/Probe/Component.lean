module

public import UniqueCFT.Conformal.Probe.Geometry
public import UniqueCFT.Observation.Collision.Derivative
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! Decompose a joint position derivative into its scalar coordinate
terms. These are the velocity and lattice derivative used by the
collision estimates, with no change of step size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Set Observation.Collision

variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

/-- Change a single label in a single direction. -/
def axes (e : I → X) (k : I × Fin n) : Fin n → X := Pi.single k.2 (e k.1)

/-- Apply the same spatial velocity independently to each label. -/
def rates (v : ℝ → X → I → ℝ) (t : ℝ) (x : Fin n → X) (k : I × Fin n) : ℝ :=
  v t (x k.2) k.1

omit [NormedSpace ℝ X] in
theorem axes_norm_le (e : I → X) (he : ∀ i, ‖e i‖ ≤ 1) (k : I × Fin n) :
    ‖axes e k‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  by_cases hi : i = k.2
  · subst i
    simpa only [axes, Pi.single_eq_same] using he k.1
  · simp [axes, Pi.single_eq_of_ne hi]

theorem centered_axes_eq (h : ℝ) (e : I → X) (f : (Fin n → X) → ℝ)
    (x : Fin n → X) (k : I) (i : Fin n) :
    centered h (axes e (k, i)) f x =
      (f (Function.update x i (x i + h • e k)) -
        f (Function.update x i (x i - h • e k))) / (2 * h) := by
  have ha : x + h • axes e (k, i) = Function.update x i (x i + h • e k) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [axes]
    · simp [axes, hj]
  have hs : x - h • axes e (k, i) = Function.update x i (x i - h • e k) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [axes]
    · simp [axes, hj]
  rw [centered, ha, hs]

theorem centered_single (h : ℝ) (a : X) (f : (Fin n → X) → ℝ)
    (x : Fin n → X) (i : Fin n) :
    centered h (Pi.single i a) f x =
      (f (x + Pi.single i (h • a)) - f (x - Pi.single i (h • a))) / (2 * h) := by
  have he : h • (Pi.single i a : Fin n → X) = Pi.single i (h • a) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  rw [centered, he]

variable [Fintype I]

theorem vector_axes (e : I → X) (v : ℝ → X → I → ℝ) (t : ℝ) (x : Fin n → X) :
    vector (axes e) (rates v t x) = fun i => vector e (v t (x i)) := by
  funext i
  rw [vector, Fintype.sum_prod_type, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp [rates, axes]
  · intro j _ hji
    simp [axes, Pi.single_eq_of_ne (Ne.symm hji)]
  · simp

theorem positions_derivative {e : I → X} {v : ℝ → X → I → ℝ} {g : X → ℝ → X}
    {x : Fin n → X} {t : ℝ}
    (hd : ∀ i, HasDerivAt (g (x i)) (vector e (v t (g (x i) t))) t) :
    HasDerivAt (positions g x) (vector (axes e) (rates v t (positions g x t))) t := by
  rw [vector_axes]
  exact hasDerivAt_pi.mpr hd

variable {B : Type*} {e : I → X} {v : ℝ → X → I → ℝ} {h ε : ℝ}
  {f : B → (Fin n → X) → ℝ} {T : I → Terms B X n}

/-- The same moment kernel is used for all scalar components. -/
structure Components (e : I → X) (h : ℝ) (f : B → (Fin n → X) → ℝ)
    (v : X → I → ℝ) (T : I → Terms B X n) : Prop where
  velocity : ∀ k x, (T k).v x = v x k
  difference : ∀ k z i, (T k).D z i = centered h (Pi.single i (e k)) (f z.1) z.2

theorem Components.sum_eq {u : X → I → ℝ} (hc : Components e h f u T)
    (z : B × (Fin n → X)) (hz : Separated ε z.2) :
    (∑ k, (T k).derivative ε z) =
      directional h (axes e) (fun x k => u (x k.2) k.1) (f z.1) z.2 := by
  classical
  rw [directional, Fintype.sum_prod_type]
  simp only [Terms.derivative, ite_eq_left hz, hc.velocity, hc.difference, axes]

end UniqueCFT.Probe
end
