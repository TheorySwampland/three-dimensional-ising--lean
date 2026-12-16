module

public import UniqueCFT.Analysis.Modular.Limit.Projection
public import UniqueCFT.Analysis.Modular.Vacuum
import Mathlib.Tactic.Linarith

/-!
# Convergence from a noncyclic subalgebra

On the approximating side no modular group is assumed on the entire
Hilbert space. A low-frequency estimate on the tested vector suffices.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter Complex
open scoped Topology

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def window (K : ClosedSubmodule ℝ E) (n : ℕ) : E →L[ℂ] E :=
  cfc (middle n) (compression K)

def clipped (K : ClosedSubmodule ℝ E) (n : ℕ) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp (t • (I • cfc (frequency n) (compression K)))

def OnWindows (K : ClosedSubmodule ℝ E) (t : ℝ) (x y : E) : Prop :=
  ∀ n, dist y (clipped K n t (window K n x)) ≤ dist x (window K n x)

variable {K : ι → ClosedSubmodule ℝ E} {S : StandardSubspace E} {l : Filter ι}

theorem compression_limit (h : S.toClosedSubmodule ≤ innerLimit K l)
    (k : S.toClosedSubmodule.symplComp ≤ innerLimit (fun i => (K i).symplComp) l) :
    StrongOp (fun i => compression (K i)) l (transform S) := by
  intro x
  have h₁ := proj_limit h k x
  have h₂ := (proj_limit h k (I • x)).const_smul (-I)
  simp only [proj_I, ← mul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at h₂
  exact (h₁.add h₂).const_smul (1/2 : ℝ)

theorem StrongOp.window_limit (h : StrongOp (fun i => compression (K i)) l (transform S))
    {x : ι → E} {v : E} (hx : Tendsto x l (𝓝 v)) (n : ℕ) :
    Tendsto (fun i => window (K i) n (x i)) l (𝓝 (low S n v)) := by
  have hc : StrongOp (fun i => window (K i) n) l (low S n) :=
    StrongOp.cfc_compression (S := K) (T := S.toClosedSubmodule) h (middle_continuous n)
  have hb (i : ι) : ‖window (K i) n‖ ≤ 1 := by
    unfold window
    apply norm_cfc_le zero_le_one
    intro s _
    rw [Real.norm_eq_abs, abs_of_nonneg (middle_mem n s).1]
    exact (middle_mem n s).2
  exact hc.apply hb hx

theorem StrongOp.clipped_limit (h : StrongOp (fun i => compression (K i)) l (transform S))
    (n : ℕ) (t : ℝ) :
    StrongOp (fun i => clipped (K i) n t) l (approx S n t) := by
  let G (i : ι) := cfc (frequency n) (compression (K i))
  have hg : StrongOp G l (generator S n) :=
    StrongOp.cfc_compression (S := K) (T := S.toClosedSubmodule) h (frequency_continuous n)
  have he : StrongOp (fun i => t • (I • G i)) l (t • (I • generator S n)) :=
    fun x => ((hg x).const_smul I).const_smul t
  apply he.exp (K := ‖t‖ * level n)
  intro i
  rw [norm_smul, norm_smul, norm_I, one_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact norm_cfc_le (level_pos n).le (fun s _ => frequency_norm n s)

theorem clipped_bound (K : ClosedSubmodule ℝ E) (n : ℕ) (t : ℝ) :
    ‖clipped K n t‖ ≤ 1 := by
  have hu : clipped K n t ∈ unitary (E →L[ℂ] E) := by
    let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    have h : IsSelfAdjoint (cfc (frequency n) (compression K)) := (cfc_star _ _).symm
    have hs := h.smul_mem_skewAdjoint Complex.conj_I
    rw [skewAdjoint.mem_iff, star_smul, star_trivial, skewAdjoint.mem_iff.mp hs, smul_neg]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, ContinuousLinearMap.norm_map_of_mem_unitary hu]

theorem onWindows_limit {x y : ι → E} {v : E} {t : ℝ}
    (h : StrongOp (fun i => compression (K i)) l (transform S))
    (hx : Tendsto x l (𝓝 v)) (hw : ∀ᶠ i in l, OnWindows (K i) t (x i) (y i)) :
    Tendsto y l (𝓝 (motion S t v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (low_tendsto S v) (ε/4) (by linarith)).exists
  have ht := h.window_limit hx n
  have hc := (h.clipped_limit n t).apply (fun i => clipped_bound (K i) n t) ht
  rw [← motion_low] at hc
  have hv : dist v (low S n v) < ε/2 := by rw [dist_comm]; linarith
  filter_upwards [hw, (hx.dist ht).eventually (gt_mem_nhds hv),
    Metric.tendsto_nhds.mp hc (ε/4) (by linarith)] with i hi h₁ h₂
  have h₃ := dist_triangle (y i) (clipped (K i) n t (window (K i) n (x i))) (motion S t v)
  have h₄ := dist_triangle (clipped (K i) n t (window (K i) n (x i)))
    (motion S t (low S n v)) (motion S t v)
  rw [(motion S t).isometry.dist_eq] at h₄
  linarith only [hi n, h₁, h₂, h₃, h₄, hn]

end UniqueCFT.Modular
end
