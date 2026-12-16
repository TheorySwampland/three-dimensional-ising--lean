module

public import UniqueCFT.Analysis.Modular.Limit.Motion
import Mathlib.Tactic.Linarith

/-!
# Two-sided approximation of standard subspaces

The inner limit consists of vectors at vanishing distance from the
moving closed spaces. It suffices to have inner approximation of a real
subspace and of its symplectic complement.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter Complex ClosedSubmodule
open scoped Topology

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : ι → ClosedSubmodule ℝ E} {l : Filter ι} {T : ClosedSubmodule ℝ E}

theorem proj_dist (T : ClosedSubmodule ℝ E) (x y : E) :
    dist (proj T x) (proj T y) ≤ dist x y := by
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact Submodule.norm_starProjection_apply_le _ _

/-- Closed space of vectors approached in norm by the moving spaces. -/
def innerLimit (S : ι → ClosedSubmodule ℝ E) (l : Filter ι) : ClosedSubmodule ℝ E where
  toSubmodule :=
    { carrier := {x | Tendsto (fun i => proj (S i) x) l (𝓝 x)}
      zero_mem' := by simp; exact tendsto_const_nhds
      add_mem' := by
        intro x y hx hy
        simpa only [Set.mem_ofPred_eq, map_add] using hx.add hy
      smul_mem' := by
        intro r x hx
        simpa only [Set.mem_ofPred_eq, map_smul] using hx.const_smul r }
  isClosed' := by
    apply isClosed_of_closure_subset
    intro x hx
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hp : 0 < ε/3 := by linarith
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx _ hp
    filter_upwards [Metric.tendsto_nhds.mp hy _ hp] with i hi
    have h₁ := dist_triangle (proj (S i) x) (proj (S i) y) x
    have h₂ := dist_triangle (proj (S i) y) y x
    rw [dist_comm y x] at h₂
    linarith only [h₁, h₂, proj_dist (S i) x y, hi, hxy]

theorem mem_innerLimit {x : E} :
    x ∈ innerLimit S l ↔ Tendsto (fun i => proj (S i) x) l (𝓝 x) := Iff.rfl

theorem innerLimit_of_tendsto {x : E} {y : ι → E} (h : Tendsto y l (𝓝 x))
    (hm : ∀ᶠ i in l, y i ∈ S i) : x ∈ innerLimit S l := by
  apply mem_innerLimit.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hm, Metric.tendsto_nhds.mp h _ (half_pos hε)] with i hi ht
  have hp := proj_dist (S i) x (y i)
  rw [proj_eq_self.mpr hi, dist_comm x (y i)] at hp
  linarith only [dist_triangle (proj (S i) x) (y i) x, hp, ht]

theorem innerLimit_of_eventually {x : E} (hm : ∀ᶠ i in l, x ∈ S i) : x ∈ innerLimit S l :=
  innerLimit_of_tendsto (y := fun _ => x) tendsto_const_nhds hm

theorem mulI_innerLimit (h : T ≤ innerLimit S l) :
    T.mulI ≤ innerLimit (fun i => (S i).mulI) l := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_mulI_iff.mp hx
  apply mem_innerLimit.mpr
  simp only [proj_mul_I]
  exact (mem_innerLimit.mp (h hy)).const_smul I

theorem proj_limit (h : T ≤ innerLimit S l)
    (k : T.symplComp ≤ innerLimit (fun i => (S i).symplComp) l) (x : E) :
    Tendsto (fun i => proj (S i) x) l (𝓝 (proj T x)) := by
  have hk : Tᗮ ≤ innerLimit (fun i => (S i)ᗮ) l := by
    simpa only [mulI_symplComp, symplComp, mulI_mulI_eq] using mulI_innerLimit k
  have h₁ := mem_innerLimit.mp (h (proj_mem T x))
  have h₂ := mem_innerLimit.mp (hk (proj_mem Tᗮ x))
  simp only [proj_perp] at h₂
  have h₃ := h₁.add (h₂.const_sub (x - proj T x))
  simp only [sub_sub_cancel, map_sub, add_sub_cancel, sub_self, add_zero] at h₃
  exact h₃

theorem transform_limit {S : ι → StandardSubspace E} {T : StandardSubspace E}
    (h : T.toClosedSubmodule ≤ innerLimit (fun i => (S i).toClosedSubmodule) l)
    (k : T.toClosedSubmodule.symplComp ≤
      innerLimit (fun i => (S i).toClosedSubmodule.symplComp) l) :
    StrongOp (fun i => transform (S i)) l (transform T) := by
  intro x
  have h₁ := proj_limit h k x
  have h₂ := (proj_limit h k (I • x)).const_smul (-I)
  simp only [proj_I, ← mul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at h₂
  exact (h₁.add h₂).const_smul (1/2 : ℝ)

end UniqueCFT.Modular
end
