module

public import UniqueCFT.Lattice.Report.Null.Reverse
public import UniqueCFT.Lattice.Report.Lift.PairTower
import Mathlib.Tactic.Linarith

/-! Both the chart reverse map and the finite reverse posterior act
contractively on all continuous readings. The exponential bounds
are used only on finite approximations of the input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Filter Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {μ : FieldLaw} {K : Lift.Kernel P.menu.A}
    {n : ℕ} {Y : ∀ j, Allowed P (s j*n)} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {u : Space P.menu.A} {R C : ℝ}
    {f g : (Site → P.menu.A) → ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]

namespace Radial.Step

theorem expect_full (hu : u ∈ D.inputs) (hf : Continuous f) (x : Site → P.menu.A) :
    Tendsto (fun j => D.expect j x u f) atTop (𝓝 (D.reverse u f x)) := by
  have : Nonempty P.menu.A := ⟨a⟩
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨k,hk⟩ := Null.finite_reading a hf (show 0 < ε/4 by positivity)
  let g := f ∘ cut a k
  obtain ⟨B,hg⟩ := (cut_reads a k f).boxBound standard
  obtain ⟨l,hl⟩ := Metric.cauchySeq_iff.mp (D.expect_limit x hu hg).cauchySeq
    (ε/4) (by positivity)
  refine ⟨l,fun i hi j hj => ?_⟩
  have ht (i : ℕ) : dist (D.expect i x u f) (D.expect i x u g) ≤ ε/4 :=
    D.expect_gap i x u hk
  apply (dist_triangle _ (D.expect i x u g) _).trans_lt
  apply (add_le_add (ht _) ((dist_triangle _ (D.expect j x u g) _).trans
    (add_le_add (hl i hi j hj).le ((dist_comm _ _).trans_le (ht _))))).trans_lt
  linarith

theorem full_gap (hu : u ∈ D.inputs) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z, |f z - g z| ≤ C) (x : Site → P.menu.A) :
    dist (D.reverse u f x) (D.reverse u g x) ≤ C :=
  le_of_tendsto ((expect_full hu hf x).dist (expect_full hu hg x))
    (.of_forall fun j => D.expect_gap j x u h)

theorem full_bound (hu : u ∈ D.inputs) (hf : Continuous f)
    (h : ∀ z, |f z| ≤ C) (x : Site → P.menu.A) :
    |D.reverse u f x| ≤ C :=
  le_of_tendsto (expect_full hu hf x).abs
    (.of_forall fun _ => Law.abs_mean_bound _ fun _ => h _)

end Radial.Step

namespace Lift

omit [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A] in
theorem finiteBack_reads (D : Step P n w a) (u : Space P.menu.A) (O : Finset Site)
    (f : (Site → P.menu.A) → ℝ) :
    Reads O (fun x => finiteBack μ K D u O x f) := by
  intro x y hxy
  have he : factor D u O x = factor D u O y := by
    funext z
    exact Finset.prod_congr rfl fun i hi => congrArg (Law.mass _) (hxy i hi)
  simp only [finiteBack,weighted,he]

namespace Mixed

variable (hm : Mixed s W μ K) (hK : Local K R) (hr : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u))

include hm hK hu

omit [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A] in
theorem finiteBack_gap (O : Finset Site) (x : Site → P.menu.A)
    (h : ∀ z, |f z - g z| ≤ C) :
    dist (finiteBack μ K D u O x f) (finiteBack μ K D u O x g) ≤ C := by
  rw [Real.dist_eq]
  exact le_of_tendsto (((hm.back_limit (D := D) O x f hK hu).sub
    (hm.back_limit O x g hK hu)).abs)
    (.of_forall fun j => (W j).back_gap _ _ _ a O x h)

include hr

theorem full_uniform_back (hf : Continuous f) :
    TendstoUniformly (fun j x => finiteBack μ K D u (box j) x f)
      (D.reverse u f) atTop := by
  have : Nonempty P.menu.A := ⟨a⟩
  have hi : u ∈ D.inputs := (show IsClosed D.inputs from isClosed_closure).mem_of_tendsto hu
    (.of_forall fun j => subset_closure ⟨_,_,_,hr j,rfl⟩)
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  obtain ⟨k,hk⟩ := Null.finite_reading a hf (show 0 < ε/4 by positivity)
  let g := f ∘ cut a k
  have hg : Reads (box k) g := cut_reads a k f
  obtain ⟨B,hb⟩ := hg.boxBound standard
  filter_upwards [hm.uniform_back hK hr hu hb (ε/4) (by positivity)] with j hj x
  have h₁ := Step.full_gap hi hf hg.continuous hk x
  have h₂ : dist (D.reverse u g x) (finiteBack μ K D u (box j) x g) ≤ ε/4 := by
    rw [dist_comm,Real.dist_eq]
    exact hj x
  have h₃ : dist (finiteBack μ K D u (box j) x g) (finiteBack μ K D u (box j) x f) ≤ ε/4 :=
    (dist_comm _ _).trans_le (hm.finiteBack_gap hK hu _ _ hk)
  apply (dist_triangle _ (D.reverse u g x) _).trans_lt
  exact (add_le_add h₁ ((dist_triangle _ (finiteBack μ K D u (box j) x g) _).trans
    (add_le_add h₂ h₃))).trans_lt (by linarith)

theorem reverse_full_continuous (hf : Continuous f) : Continuous (D.reverse u f) := by
  have : Nonempty P.menu.A := ⟨a⟩
  exact (hm.full_uniform_back hK hr hu hf).continuous
    (.of_forall fun _ => (finiteBack_reads _ _ _ _).continuous)

end Mixed
end Lift
end UniqueCFT.Report
end
