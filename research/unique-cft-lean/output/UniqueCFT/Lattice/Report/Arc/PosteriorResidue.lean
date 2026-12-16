module

public import UniqueCFT.Lattice.Report.Arc.PosteriorReverse
public import UniqueCFT.Lattice.Report.Arc.PosteriorBase
public import UniqueCFT.Lattice.Report.Null.FullReverse
import Mathlib.Tactic.Linarith

/-! Agreement of the residue with the actual inverse conditional
expectation. Aligned finite boxes and the larger buffered boxes
have the same limit for every continuous reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Null Radial Filter
open scoped Classical TensorProduct Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a) {u : Space P.menu.A}

theorem Radial.Step.aligned_limit [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hu : u ∈ D.inputs) (ho : Odd n) {f : (Site → P.menu.A) → ℝ}
    (hf : Continuous f) (x e : Site → P.menu.A) :
    Tendsto (fun j => D.aligned j x e u f) atTop (𝓝 (D.reverse u f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m,hm⟩ := Null.finite_reading a hf (show 0 < ε/4 by positivity)
  let g := f ∘ cut a m
  have : Nonempty P.menu.A := ⟨a⟩
  have hg : Reads (box m) g := cut_reads a m f
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuous.continuousOn
  let B := max 1 C
  have hb : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have bg (z) : |g z| ≤ B :=
    (Real.norm_eq_abs _).symm.le.trans ((hC z (Set.mem_univ _)).trans (le_max_right _ _))
  have hc (i) (hi : i ∈ box m) : Response.Block.owner n i ∈ box (m+1) :=
    owner_box D.positive (Step.box_sub (Nat.le_mul_of_pos_left m D.positive) hi)
  have ht := ((Reach.budget_limit (m+1+1)).const_mul 3).const_mul B
  simp only [mul_zero] at ht
  obtain ⟨k,hk,h₁,h₂⟩ := ((eventually_ge_atTop (m+1)).and
    ((ht.eventually_lt_const (show 0 < ε/4 by positivity)).and
      (Metric.tendsto_nhds.mp (expect_full hu hf x) (ε/4) (by positivity)))).exists
  filter_upwards [eventually_ge_atTop (k+2)] with j hj
  have h₀ : dist (D.aligned j x e u f) (D.aligned j x e u g) ≤ ε/4 := by
    rw [Real.dist_eq,aligned,aligned,← Law.mean_sub]
    exact Law.abs_mean_bound _ fun _ => hm _
  have ha := D.aligned_core (x := x) hu ho hk hj hc hg hb bg e
  have hv := D.expect_gap k x u (g := g) hm
  rw [dist_comm] at hv
  refine (dist_triangle _ (D.aligned j x e u g) _).trans_lt ?_
  refine (add_le_add h₀ ((dist_triangle _ (D.expect k x u g) _).trans
    (add_le_add ha ((dist_triangle _ (D.expect k x u f) _).trans (add_le_add hv h₂.le))))).trans_lt ?_
  linarith only [h₁]

namespace Arc.Posterior

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Null.Base A} {q : A ⊗[ℝ] Space P.menu.A} {T : Reading B n P.menu.A}

theorem Solved.reverse_residue (h : Solved w a q T) (hu : Resampling.realPart B q ∈ D.inputs)
    (ht : T.Matches D q) (ho : Odd n) (f : A ⊗[ℝ] ↥(localized P.menu.A)) :
    (coefficient B.residue.toLinearMap (reverse w a q T f)).val =
      D.reverse (Resampling.realPart B q) (coefficient B.residue.toLinearMap f).val := by
  let _ : TopologicalSpace P.menu.A := ⊥
  let _ : DiscreteTopology P.menu.A := ⟨rfl⟩
  let l := B.residue.toLinearMap
  let g := coefficient l f
  funext x
  rw [←eval_coefficient]
  refine tendsto_nhds_unique (h.limit f x (fun _ => a) l)
    ((D.aligned_limit hu ho (localized_continuous g.property) x (fun _ => a)).congr fun j => ?_)
  rw [←row_residue D ht,row_expect]
  simp only [expect,l,AlgHom.toLinearMap_apply,map_sum,map_mul,AlgHom.commutes,
    Algebra.algebraMap_self_apply]
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (eval_coefficient l _ f).symm

end Arc.Posterior
end UniqueCFT.Report
end
