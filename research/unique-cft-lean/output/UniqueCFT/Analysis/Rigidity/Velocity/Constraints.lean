module

public import UniqueCFT.Analysis.Rigidity.Chain.Speed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The velocity constraints on one finite path are the intersection
of a compact product of balls with affine inequalities. We keep the
velocities at unused vertices in their balls to avoid endpoint casts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {C : ℝ} {F : E → ℝ}

abbrev Tests (n : ℕ) := Fin n ⊕ Fin (n+1) ⊕ Fin (n+1)

def checks (F : E → ℝ) (p V : ℕ → E) (n : ℕ) : Tests n → ℝ
  | .inl i => ⟪p (i.val+1)-p i.val,V (i.val+1)-V i.val⟫ + ‖p (i.val+1)-p i.val‖^2/2
  | .inr (.inl i) => fderiv ℝ F (p i.val) (V i.val)
  | .inr (.inr i) => ⟪p i.val,V i.val⟫ + ‖p i.val‖^2/2

def available (C : ℝ) (p : ℕ → E) : Set (ℕ → E) :=
  {V | ∀ i, V i ∈ closedBall (0:E) (C*‖p i‖)}

omit [InnerProductSpace ℝ E] in
theorem available_iff {p V : ℕ → E} :
    V ∈ available C p ↔ ∀ i, ‖V i‖ ≤ C*‖p i‖ := by
  simp only [available,mem_ofPred_eq,mem_closedBall_zero_iff]

theorem failure (h : ¬Chain.Speed S F C) :
    ∃ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) ∧
      ∀ a ∈ (fun V => checks F p V n) '' available C p, ¬ a ≤ 0 := by
  by_contra! hn
  apply h
  intro n p hp
  obtain ⟨_,⟨V,hV,rfl⟩,hc⟩ := hn n p hp
  refine ⟨V,fun i hi => ⟨available_iff.mp hV i,?_,hc (.inr (.inl ⟨i,Nat.lt_succ_of_le hi⟩))⟩,?_⟩
  · have hr : ⟪p i,V i⟫ + ‖p i‖^2/2 ≤ 0 := hc (.inr (.inr ⟨i,Nat.lt_succ_of_le hi⟩))
    linarith only [hr]
  intro i hi
  have he : ⟪p (i+1)-p i,V (i+1)-V i⟫ + ‖p (i+1)-p i‖^2/2 ≤ 0 := hc (.inl ⟨i,hi⟩)
  linarith only [he]

theorem checks_continuous (F : E → ℝ) (p : ℕ → E) (n : ℕ) :
    Continuous (fun V => checks F p V n) := by
  refine continuous_pi fun i => ?_
  rcases i with i|i|i
  · exact ((continuous_const (y := p (i.val+1)-p i.val)).inner (𝕜 := ℝ)
      ((continuous_apply (i.val+1)).sub (continuous_apply i.val))).add continuous_const
  · exact (fderiv ℝ F (p i.val)).continuous.comp (continuous_apply i.val)
  exact ((continuous_const (y := p i.val)).inner (𝕜 := ℝ)
    (continuous_apply i.val)).add continuous_const

theorem checks_convex (F : E → ℝ) (p : ℕ → E) (n : ℕ) (C : ℝ) :
    Convex ℝ ((fun V => checks F p V n) '' available C p) := by
  rintro _ ⟨V,hV,rfl⟩ _ ⟨W,hW,rfl⟩ u v hu hv hs
  refine ⟨u • V + v • W,fun i => convex_closedBall (0:E) _ (hV i) (hW i) hu hv hs,?_⟩
  have add_const (x y z a : ℝ) (he : z = u*x+v*y) : z + a = u*(x+a)+v*(y+a) := by
    rw [he]
    linarith only [congrArg (fun t => t*a) hs]
  funext i
  rcases i with i|i|i
  · simp only [checks,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply add_const
    simp only [inner_sub_right,inner_add_right,real_inner_smul_right]
    ring
  · simp only [checks,Pi.add_apply,Pi.smul_apply,map_add,map_smul]
  simp only [checks,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply add_const
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]

theorem checks_compact [FiniteDimensional ℝ E] (F : E → ℝ) (p : ℕ → E) (n : ℕ) (C : ℝ) :
    IsCompact ((fun V => checks F p V n) '' available C p) :=
  (isCompact_pi_infinite (fun i => isCompact_closedBall (0:E) (C*‖p i‖))).image
    (checks_continuous F p n)

end UniqueCFT.Rigidity.Velocity
end
