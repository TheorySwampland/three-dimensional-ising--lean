module

public import StressTensor.IsingIII.EvenCurrent.Variation.Frame
import StressTensor.IsingIII.EvenCurrent.Linear.Main
import Mathlib.Tactic.Linarith

/-! After integration, the first variation is a finite identity on
the leading spatial index and the magnetic word. It forces both
exchange symmetry and vanishing of every leading-slot trace. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Radial
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology
open Function (update)

variable {m : ℕ} (f : Rank.Index m → Point 2 → ℝ)
    (hc : ∀ v, Continuous (f v)) (hk : ∀ v, HasCompactSupport (f v))
    (hz : ∀ᶠ b : Point 2 in 𝓝 0, ∀ v : Rank.Index m,
      (∫ x, ∑ w, frameWeight b x v w * f w x) = 0)

include hc hk hz

private theorem flux_relation (a : Fin 3) (v : Rank.Index m) :
    (m : ℝ) * (∫ x : Point 2, x a * f v x) =
      ∑ k : Fin m, ((∫ x : Point 2, x (v k) * f (update v k a) x) -
        if v k = a then ∑ j : Fin 3, ∫ x : Point 2, x j * f (update v k j) x else 0) := by
  let A (b : Fin 3) (w : Rank.Index m) (x : Point 2) := x b * f w x
  have hi (b : Fin 3) (w : Rank.Index m) : Integrable (A b w) volume :=
    ((continuous_apply b).mul (hc w)).integrable_of_hasCompactSupport (hk w).mul_left
  let T (k : Fin m) (x : Point 2) :=
    if v k = a then ∑ j : Fin 3, A j (update v k j) x else 0
  have hT (k : Fin m) : Integrable (T k) volume := by
    by_cases he : v k = a
    · simp only [T, ite_eq_left he]
      exact integrable_finsetSum _ fun j _ => hi j _
    simp only [T, ite_eq_right he]
    exact integrable_zero _ _ _
  have htrace (k : Fin m) : (∫ x, T k x) =
      if v k = a then ∑ j : Fin 3, ∫ x, A j (update v k j) x else 0 := by
    by_cases he : v k = a
    · simp only [T, ite_eq_left he]
      exact integral_finsetSum _ fun j _ => hi j _
    simp [T, he]
  have hs (k : Fin m) : Integrable (fun x => A (v k) (update v k a) x - T k x) volume :=
    (hi _ _).sub (hT k)
  have h := flux_variation f hc hk hz a v
  change (∫ x : Point 2, 2 * ((∑ k, (A (v k) (update v k a) x - T k x)) -
    (m : ℝ) * A a v x)) = 0 at h
  rw [integral_const_mul, integral_sub (integrable_finsetSum _ fun k _ => hs k)
    ((hi a v).const_mul _), integral_finsetSum _ (fun k _ => hs k), integral_const_mul] at h
  simp_rw [integral_sub (hi _ _) (hT _), htrace] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)).symm

/-- Exchange the spatial factor in a first moment with any index of the word. -/
theorem flux_symmetry : ∀ (a : Fin 3) (v : Rank.Index m) (k : Fin m),
    (∫ x : Point 2, x a * f v x) = ∫ x : Point 2, x (v k) * f (update v k a) x :=
  linear_symmetric (fun a v => ∫ x : Point 2, x a * f v x) (flux_relation f hc hk hz)

/-- Contracting the spatial factor with a word slot gives zero. -/
theorem flux_tracefree : ∀ (v : Rank.Index m) (k : Fin m),
    (∑ a : Fin 3, ∫ x : Point 2, x a * f (update v k a) x) = 0 :=
  linear_tracefree (fun a v => ∫ x : Point 2, x a * f v x) (flux_relation f hc hk hz)

end StressTensor.IsingIII.EvenCurrent
end
