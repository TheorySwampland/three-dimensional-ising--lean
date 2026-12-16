module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! An entire group of projections admits a common displacement
bound whenever the shifted sets contain a common witness. The order
can be changed by interpolation, at a charge independent of the size
of the group. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v x y z : E} {L M m δ a b : ℝ} {p q : List (Pass E)}

def holds (p : List (Pass E)) (x z : E) : Prop :=
  ∀ a ∈ p, z-a.slope • (x-a.center) ∈ a.ball.carrier

def variation : List (Pass E) → E → E → ℝ
  | [], _, _ => 0
  | a :: p, x, y => |a.weight y-a.weight x| + variation p x y

theorem near (h : holds p x z) (u : E) : ‖run p x u-z‖ ≤ ‖u-z‖ := by
  simpa only [run_fixed h] using run_nonexpansive p x z u

theorem reorder (h : holds p x z) (g : holds q x z) (u : E) :
    ‖run p x u - run q x u‖ ≤ 2*‖u-z‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_
  rw [norm_sub_rev z,two_mul]
  exact add_le_add (near h u) (near g u)

theorem permutation (h : holds p x z) (e : p.Perm q) (u : E) :
    ‖run p x u - run q x u‖ ≤ 2*‖u-z‖ :=
  reorder h (fun a ha => h a (e.mem_iff.mpr ha)) u

theorem variation_nonneg (p : List (Pass E)) (x y : E) : 0 ≤ variation p x y := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => exact add_nonneg (abs_nonneg _) ih

theorem cost_bound (h : holds p y z) (x u v : E) :
    cost p x y u v ≤ variation p x y * ‖v-z‖ := by
  induction p generalizing u v with
  | nil => simp only [cost,variation,zero_mul,le_refl]
  | cons a p ih =>
    have ha := h a List.mem_cons_self
    have hp : holds p y z := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hu : ‖a.step y v-z‖ ≤ ‖v-z‖ := near (p := [a]) (x := y)
      (fun b hb => by simpa only [List.mem_singleton.mp hb] using ha) v
    have hv : a.residual y v ≤ ‖v-z‖ := by
      rw [norm_sub_rev]
      exact a.ball.adjust_near ha
    rw [cost,variation,add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hv) (abs_nonneg _))
      ((ih hp _ _).trans (mul_le_mul_of_nonneg_left hu (variation_nonneg _ _ _)))

theorem group_increment (ho : ordered L M p) (hi : Increment L m x y u v)
    (h : holds p y z) (hc : variation p x y*‖v-z‖ ≤ δ*‖y-x‖) :
    Increment M (m-δ) x y (run p x u) (run p y v) :=
  run_increment ho hi ((cost_bound h _ _ _).trans hc)

theorem common_increment (ho : ordered L M p) (hi : Increment L m x y u v)
    (h : ∀ a ∈ p, a.weight x = a.weight y) :
    Increment M m x y (run p x u) (run p y v) := by
  have hc : cost p x y u v = 0 := by
    clear ho hi
    induction p generalizing u v with
    | nil => rfl
    | cons a p ih =>
      rw [cost,toll,h a List.mem_cons_self,sub_self,abs_zero,zero_mul,zero_add]
      exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
  simpa only [sub_zero] using run_increment (δ := 0) ho hi (by rw [hc,zero_mul])

theorem change_order (ho : ordered L M p) (ho' : ordered L M q) (hi : Increment L m x y u v)
    (h : ∀ a ∈ p, a.weight x = a.weight y) (e : p.Perm q)
    (hz : holds p y z) (ha : a ∈ Icc (0:ℝ) 1)
    (hd : |b-a| *(2*‖v-z‖) ≤ δ*‖y-x‖) :
    Increment M (m-δ) x y (interpolate a (run p x u) (run q x u))
      (interpolate b (run p y v) (run q y v)) := by
  refine (common_increment ho hi h).switch
    (common_increment ho' hi (fun a ha => h a (e.mem_iff.mpr ha))) ha ?_
  rw [norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left (permutation hz e v) (abs_nonneg _)).trans hd

end UniqueCFT.Rigidity.Velocity.Pass
end
