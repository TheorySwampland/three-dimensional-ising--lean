module

public import UniqueCFT.Analysis.Modular.Limit.Calculus
public import UniqueCFT.Analysis.Modular.Flow
import Mathlib.Tactic.Linarith

/-!
# Strong convergence of the modular motion

Only the bounded transforms are tested. First fix a spectral window
for the limiting subspace, then transfer that same window to the
approximating subspaces.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter Complex
open scoped Topology

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : ι → StandardSubspace E} {T : StandardSubspace E} {l : Filter ι}

theorem StrongOp.approx_limit (h : StrongOp (fun i => transform (S i)) l (transform T))
    (n : ℕ) (t : ℝ) :
    StrongOp (fun i => approx (S i) n t) l (approx T n t) := by
  have hg : StrongOp (fun i => generator (S i) n) l (generator T n) :=
    h.cfc_transform (frequency_continuous n)
  have hc : StrongOp (fun i => t • (I • generator (S i) n)) l
      (t • (I • generator T n)) :=
    fun x => ((hg x).const_smul I).const_smul t
  apply hc.exp (K := ‖t‖ * level n)
  intro i
  rw [norm_smul, norm_smul, norm_I, one_mul]
  exact mul_le_mul_of_nonneg_left (generator_bound _ _) (norm_nonneg _)

theorem StrongOp.motion_low_limit (h : StrongOp (fun i => transform (S i)) l (transform T))
    (n : ℕ) (t : ℝ) (x : E) :
    Tendsto (fun i => motion (S i) t (low (S i) n x)) l (𝓝 (motion T t (low T n x))) := by
  simp only [motion_low]
  have hb (i : ι) : ‖approx (S i) n t‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    exact fun y => by rw [one_mul, approx_norm]
  exact (h.approx_limit n t).apply hb (h.cfc_transform (middle_continuous n) x)

theorem StrongOp.motion_limit (h : StrongOp (fun i => transform (S i)) l (transform T))
    (t : ℝ) (x : E) :
    Tendsto (fun i => motion (S i) t x) l (𝓝 (motion T t x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/5 := by linarith
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (low_tendsto T x) _ hp).exists
  have ht : Tendsto (fun i => low (S i) n x) l (𝓝 (low T n x)) :=
    h.cfc_transform (middle_continuous n) x
  filter_upwards [Metric.tendsto_nhds.mp ht _ hp,
    Metric.tendsto_nhds.mp (h.motion_low_limit n t x) _ hp] with i hi hu
  have h₁ := dist_triangle (motion (S i) t x) (motion (S i) t (low (S i) n x)) (motion T t x)
  have h₂ := dist_triangle (motion (S i) t (low (S i) n x)) (motion T t (low T n x)) (motion T t x)
  rw [(motion (S i) t).isometry.dist_eq, dist_comm x] at h₁
  rw [(motion T t).isometry.dist_eq] at h₂
  linarith only [h₁, h₂, hi, hu, hn, hε, dist_triangle (low (S i) n x) (low T n x) x]

end UniqueCFT.Modular
end
