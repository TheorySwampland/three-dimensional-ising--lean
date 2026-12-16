module

public import UniqueCFT.Lattice.Report.Arc.TaylorAction
public import UniqueCFT.Lattice.Report.Arc.TaylorDirection
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! A vector-valued Leibniz formula for evaluation of bounded linear
maps. All scalar powers are taken in the fixed coefficient algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct Filter
open scoped TensorProduct Classical Topology

variable {A E F G : Type} [CommRing A] [Algebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Jet

theorem linear_merge (a : ℕ → A ⊗[ℝ] (F →L[ℝ] G)) (b : ℕ → A ⊗[ℝ] F) (n : ℕ) :
    ((n:ℝ)+1) • (∑ k ∈ Finset.range (n+2), linearAction (a k) (b (n+1-k))) =
      ∑ k ∈ Finset.range (n+1),
        (linearAction (((k:ℝ)+1) • a (k+1)) (b (n-k)) +
        linearAction (a k) ((((n-k:ℕ):ℝ)+1) • b (n-k+1))) := by
  let u (k : ℕ) := (k:ℝ) • (linearAction (a k) (b (n+1-k)))
  let v (k : ℕ) := ((n+1-k:ℕ):ℝ) • (linearAction (a k) (b (n+1-k)))
  have h (k : ℕ) (hk : k ∈ Finset.range (n+2)) :
      ((n:ℝ)+1) • (linearAction (a k) (b (n+1-k))) = u k + v k := by
    have he : (n:ℝ)+1 = (k:ℝ) + ((n+1-k:ℕ):ℝ) := by
      exact_mod_cast (show n+1 = k + (n+1-k) by simp only [Finset.mem_range] at hk; omega)
    rw [he,add_smul]
  rw [Finset.smul_sum,Finset.sum_congr rfl h,Finset.sum_add_distrib,
    Finset.sum_range_succ' u,Finset.sum_range_succ v]
  rw [show u 0 = 0 by simp [u],show v (n+1) = 0 by simp [v],add_zero,add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have he : n+1-k = n-k+1 := by simp only [Finset.mem_range] at hk; omega
  simp only [u,v,Nat.add_sub_add_right,he,Nat.cast_add,Nat.cast_one,LinearMap.map_smul_of_tower,
    LinearMap.smul_apply]

variable [FiniteDimensional ℝ A] (B : Base A) (q : A ⊗[ℝ] E)

theorem vector_eq (n : ℕ) {f g : E → F}
    (h : f =ᶠ[𝓝 (coefficient B.residue.toLinearMap q)] g) :
    vector B q f n = vector B q g n := by
  rw [vector,vector,(h.iteratedFDeriv ℝ n).eq_of_nhds]

theorem vector_add [CompleteSpace F] (n : ℕ) {f g : E → F}
    (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (coefficient B.residue.toLinearMap q)) :
    vector B q (fun x => f x + g x) n = vector B q f n + vector B q g n := by
  change vector B q (f+g) n = _
  simp only [vector,iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt,
    add_apply,tmul_add,Finset.sum_add_distrib]

variable {f : E → F →L[ℝ] G} {g : E → F}

theorem analytic_apply {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y (g y)) x :=
  ((ContinuousLinearMap.id ℝ (F →L[ℝ] G)).analyticAt_bilinear _).comp (hf.prod hg)

variable [CompleteSpace F] [CompleteSpace G]

theorem vdiff_apply (i : Slots A) {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    vdiff q i (fun y => f y (g y)) =ᶠ[𝓝 x]
      fun y => vdiff q i f y (g y) + f y (vdiff q i g y) := by
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with y hy hz
  simp only [vdiff,fderiv_clm_apply hy.differentiableAt hz.differentiableAt,
    add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  rw [add_comm]

set_option maxHeartbeats 600000 in
theorem vector_apply (n : ℕ) (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (coefficient B.residue.toLinearMap q)) :
    vector B q (fun x => f x (g x)) n =
      ∑ k ∈ Finset.range (n+1), linearAction (vector B q f k) (vector B q g (n-k)) := by
  induction n generalizing f g with
  | zero => simp [linearAction_apply]
  | succ n ih =>
    have hh (i : Slots A) :
        vector B q (vdiff q i (fun x => f x (g x))) n =
          ∑ k ∈ Finset.range (n+1),
            (linearAction (vector B q (vdiff q i f) k) (vector B q g (n-k)) +
             linearAction (vector B q f k) (vector B q (vdiff q i g) (n-k))) := by
      have h₁ := analytic_vdiff q i hf
      have h₂ := analytic_vdiff q i hg
      rw [vector_eq B q n (vdiff_apply q i hf hg),vector_add B q n
          (analytic_apply h₁ hg) (analytic_apply hf h₂),
        ih h₁ hg,ih hf h₂,Finset.sum_add_distrib]
    apply smul_right_injective (A ⊗[ℝ] G) (show (n:ℝ)+1 ≠ 0 by positivity)
    dsimp only
    rw [vstep B q n (analytic_apply hf hg),linear_merge]
    simp only [hh,Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [vstep B q _ hf,vstep B q _ hg,map_sum,LinearMap.sum_apply,map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_add,map_smul,LinearMap.smul_apply,map_smul]

end Jet
end UniqueCFT.Report.Arc
end
