module

public import UniqueCFT.Analysis.Modular.Intertwine
import Mathlib.Tactic.Module

/-! The modular unitaries preserve the Tomita graph and the standard
subspace. On the symplectic complement the same group runs backwards. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E)

theorem flip_transform (x : E) :
    flip S (transform S x) = transform S.symplComp (flip S x) := by
  rw [transform_complement]
  simp only [flip_apply, transform_apply, map_add, map_sub, map_smul, proj_idem]
  module

theorem generator_complement (n : ℕ) : generator S.symplComp n = -generator S n := by
  have h := transform_selfAdjoint S
  have hc : cfc (fun s : ℝ => 1 - s) (transform S) = transform S.symplComp := by
    change cfc (fun s => (1 : ℝ → ℝ) s - id s) (transform S) = _
    rw [cfc_sub (1 : ℝ → ℝ) id, cfc_one ℝ _ h, cfc_id ℝ _ h, transform_one_sub]
  unfold generator
  rw [← hc, ← cfc_comp (frequency n) _ (transform S) h (frequency_continuous n).continuousOn,
    ← cfc_neg _ _]
  apply cfc_congr
  intro s _
  simp only [Function.comp_apply, frequency, sub_sub_cancel]
  ring

theorem motion_complement (t : ℝ) (x : E) : motion S.symplComp t x = motion S (-t) x := by
  refine tendsto_nhds_unique (tendsto_orbit S.symplComp t x)
    ((tendsto_orbit S (-t) x).congr fun n => ?_)
  simp only [approx, generator_complement, smul_neg, neg_smul]

theorem flip_motion (t : ℝ) (x : E) : flip S (motion S t x) = motion S t (flip S x) := by
  apply intertwine_motion
  intro n y
  rw [flip_I, generator, intertwine_cfc (flip_transform S) (frequency_continuous n)]
  change -I • generator S.symplComp n (flip S y) = _
  rw [generator_complement, neg_apply, neg_smul, smul_neg, neg_neg]
  rfl

theorem transform_motion (t : ℝ) (x : E) :
    transform S (motion S t x) = motion S t (transform S x) := by
  apply intertwine_motion (B := (transform S).restrictScalars ℝ)
  intro n y
  change transform S (I • generator S n y) = I • generator S n (transform S y)
  rw [map_smul]
  exact congrArg (I • ·) (intertwine_cfc (B := (transform S).restrictScalars ℝ)
    (S := S) (T := S) (fun _ => rfl) (frequency_continuous n) y)

theorem proj_eq_sum (x : E) :
    proj S.toClosedSubmodule x = transform S x + flip S x := by
  rw [transform_apply, flip_apply]
  module

theorem proj_eq_sub (x : E) :
    proj S.toClosedSubmodule.mulI x = transform S x - flip S x := by
  rw [transform_apply, flip_apply]
  module

variable {S} {x y : E}

/-- Two bounded equations characterize the graph, including its domain. -/
theorem graph_iff : Graph S x y ↔
    flip S y = x - transform S x ∧ flip S x = y - transform S y := by
  refine ⟨fun h => ⟨h.equation, h.swap.equation⟩, ?_⟩
  rintro ⟨hy, hx⟩
  constructor
  · rw [← proj_eq_self, proj_eq_sum, map_add, map_add, hx, hy]
    abel
  · rw [← proj_eq_self, proj_eq_sub, map_sub, map_sub, hx, hy]
    abel

theorem Graph.motion (h : Graph S x y) (t : ℝ) :
    Graph S (motion S t x) (motion S t y) := by
  rw [graph_iff, flip_motion, flip_motion, transform_motion, transform_motion,
    h.equation, h.swap.equation, map_sub, map_sub]
  exact ⟨rfl, rfl⟩

theorem motion_mem (h : x ∈ S.toClosedSubmodule) (t : ℝ) :
    motion S t x ∈ S.toClosedSubmodule := by
  have h₁ := ((Graph.fixed h).motion t).1
  have h₂ := S.toClosedSubmodule.smul_mem (1/2 : ℝ) h₁
  rwa [show (1/2 : ℝ) • (motion S t x + motion S t x) = motion S t x by module] at h₂

end UniqueCFT.Modular
end
