module

public import IsingI.PositiveCurrent.Activity
import Mathlib.Analysis.Calculus.Deriv.Pow
public import IsingI.PositiveCurrent.Differentiation

/-! Lower Taylor bounds for the marked component. All derivative signs
used below follow from the occupied-edge expansion. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

theorem nonneg_of_deriv_on_ray (F F' : ℝ → ℝ)
    (hd : ∀ t, HasDerivAt F (F' t) t) (hz : 0 ≤ F 0)
    (hp : ∀ t, 0 ≤ t → 0 ≤ F' t) : ∀ t, 0 ≤ t → 0 ≤ F t := by
  have hm : MonotoneOn F (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t ht => hp t (interior_subset ht))
  exact fun t ht => hz.trans (hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht)

private theorem ray_comparison (F F' G G' : ℝ → ℝ)
    (hdF : ∀ t, HasDerivAt F (F' t) t) (hdG : ∀ t, HasDerivAt G (G' t) t)
    (hz : G 0 ≤ F 0) (hp : ∀ t, 0 ≤ t → G' t ≤ F' t) : ∀ t, 0 ≤ t → G t ≤ F t :=
  fun t ht => sub_nonneg.mp (nonneg_of_deriv_on_ray
    (fun t => F t - G t) (fun t => F' t - G' t) (fun t => (hdF t).sub (hdG t))
    (sub_nonneg.mpr hz) (fun t ht => sub_nonneg.mpr (hp t ht)) t ht)

/-- With one label already distinguished, the first and third powers
of the field supply the remaining labels of two- and four-mark components. -/
theorem connMoment_first_lower (f : V → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : ℝ) (hh : 0 ≤ h) :
    (2*h) • g.connMoment f 0 2 + (4/3 * h^3) • g.connMoment f 0 4 ≤
      g.connMoment f h 1 := by
  intro D
  let C (n : ℕ) (t : ℝ) := g.connMoment f t n D
  have hp (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ C n t :=
    g.connMoment_nonneg f t hf ht n D
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (C n) (2 * C (n+1) t) t :=
    g.connMoment_deriv f n D t
  have h4 : ∀ t, 0 ≤ t → C 4 0 ≤ C 4 t :=
    ray_comparison (C 4) (fun t => 2 * C 5 t) (fun _ => C 4 0) (fun _ => 0)
      (hd 4) (fun t => hasDerivAt_const _ _) le_rfl
      (fun t ht => mul_nonneg (by norm_num) (hp 5 t ht))
  have h3 : ∀ t, 0 ≤ t → 2*t * C 4 0 ≤ C 3 t := by
    apply ray_comparison (C 3) (fun t => 2 * C 4 t) _ (fun _ => 2 * C 4 0) (hd 3)
    · intro t
      exact (((hasDerivAt_id' t).const_mul 2).mul_const (C 4 0)).congr_deriv (by ring)
    · simpa using hp 3 0 le_rfl
    · intro t ht
      exact mul_le_mul_of_nonneg_left (h4 t ht) (by norm_num)
  have h2 : ∀ t, 0 ≤ t → C 2 0 + 2*t^2 * C 4 0 ≤ C 2 t := by
    apply ray_comparison (C 2) (fun t => 2 * C 3 t) _
      (fun t => 2 * (2*t * C 4 0)) (hd 2)
    · intro t
      exact (((((hasDerivAt_id' t).pow 2).const_mul 2).mul_const (C 4 0)).const_add
        (C 2 0)).congr_deriv (by norm_num; ring)
    · simp
    · intro t ht
      exact mul_le_mul_of_nonneg_left (h3 t ht) (by norm_num)
  have h1 : ∀ t, 0 ≤ t → 2*t * C 2 0 + 4/3*t^3 * C 4 0 ≤ C 1 t := by
    apply ray_comparison (C 1) (fun t => 2 * C 2 t) _
      (fun t => 2 * (C 2 0 + 2*t^2 * C 4 0)) (hd 1)
    · intro t
      exact ((((hasDerivAt_id' t).const_mul 2).mul_const (C 2 0)).add
        ((((hasDerivAt_id' t).pow 3).const_mul (4/3)).mul_const (C 4 0))).congr_deriv
        (by norm_num; ring)
    · simpa using hp 1 0 le_rfl
    · intro t ht
      exact mul_le_mul_of_nonneg_left (h2 t ht) (by norm_num)
  exact h1 h hh

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
