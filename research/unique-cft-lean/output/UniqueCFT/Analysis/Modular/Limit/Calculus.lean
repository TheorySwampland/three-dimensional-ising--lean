module

public import UniqueCFT.Analysis.Modular.Limit.Operator
public import UniqueCFT.Analysis.Modular.Limit.Compression
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.Linarith

/-!
# Strong continuity of the real functional calculus

All bounded Tomita transforms have spectrum in the same compact interval.
Uniform approximation on that interval controls moving operators at once.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter
open scoped Topology ContinuousFunctionalCalculus

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private abbrev interval := C(Set.Icc (-1 : ℝ) 1, ℝ)

private abbrev calcOn (S : ClosedSubmodule ℝ E) :=
  cfcHomSuperset (compression_selfAdjoint S) (spectrum_compression S)

private theorem calc_bound (S : ClosedSubmodule ℝ E) (f : interval) :
    ‖calcOn S f‖ ≤ ‖f‖ := by
  rw [calcOn, cfcHomSuperset_apply, norm_cfcHom _ _ (compression_selfAdjoint S)]
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => f.norm_coe_le_norm _

private theorem calc_dist (S : ClosedSubmodule ℝ E) (f g : interval) (x : E) :
    dist (calcOn S f x) (calcOn S g x) ≤ ‖f-g‖ * ‖x‖ := by
  rw [dist_eq_norm, ← sub_apply, ← map_sub]
  exact ((calcOn S (f-g)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (calc_bound _ _) (norm_nonneg _))

variable {S : ι → ClosedSubmodule ℝ E} {T : ClosedSubmodule ℝ E} {l : Filter ι}

private theorem calculus (h : StrongOp (fun i => compression (S i)) l (compression T))
    (f : interval) : StrongOp (fun i => calcOn (S i) f) l (calcOn T f) := by
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    intro x
    change Tendsto (fun i => calcOn (S i) (algebraMap ℝ _ r) x) l
      (𝓝 (calcOn T (algebraMap ℝ _ r) x))
    simp only [AlgHomClass.commutes]
    exact tendsto_const_nhds
  | id =>
    simp only [calcOn, cfcHomSuperset_id]
    exact h
  | star_id =>
    simp only [calcOn, map_star, cfcHomSuperset_id, (compression_selfAdjoint _).star_eq]
    exact h
  | add f g hf hg =>
    simp only [map_add]
    exact fun x => (hf x).add (hg x)
  | mul f g hf hg =>
    simp only [map_mul]
    exact hf.mul (fun _ => calc_bound _ _) hg
  | frequently f hf =>
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hh : Continuous (fun g : interval => ‖f-g‖ * ‖x‖) :=
      (continuous_const.sub continuous_id).norm.mul continuous_const
    have hp : ‖f-f‖ * ‖x‖ < ε/3 := by simp; linarith
    obtain ⟨g, hg, he⟩ := (hf.and_eventually ((hh.tendsto f).eventually (gt_mem_nhds hp))).exists
    change ‖f-g‖ * ‖x‖ < ε/3 at he
    filter_upwards [Metric.tendsto_nhds.mp (hg x) (ε/3) (by linarith)] with i hi
    have h₁ := dist_triangle (calcOn (S i) f x) (calcOn (S i) g x) (calcOn T f x)
    have h₂ := dist_triangle (calcOn (S i) g x) (calcOn T g x) (calcOn T f x)
    rw [dist_comm (calcOn T g x) (calcOn T f x)] at h₂
    linarith only [h₁, h₂, calc_dist (S i) f g x, calc_dist T f g x, hi, he]

theorem StrongOp.cfc_compression (h : StrongOp (fun i => compression (S i)) l (compression T))
    {f : ℝ → ℝ} (hf : Continuous f) :
    StrongOp (fun i => cfc f (compression (S i))) l (cfc f (compression T)) := by
  simp_rw [fun U : ClosedSubmodule ℝ E =>
    cfc_apply f (compression U) (compression_selfAdjoint U) hf.continuousOn]
  exact calculus h ⟨fun s => f s.val, hf.comp continuous_subtypeVal⟩


theorem StrongOp.cfc_transform {S : ι → StandardSubspace E} {T : StandardSubspace E}
    (h : StrongOp (fun i => transform (S i)) l (transform T))
    {f : ℝ → ℝ} (hf : Continuous f) :
    StrongOp (fun i => cfc f (transform (S i))) l (cfc f (transform T)) :=
  StrongOp.cfc_compression (S := fun i => (S i).toClosedSubmodule)
    (T := T.toClosedSubmodule) h hf

end UniqueCFT.Modular
end
