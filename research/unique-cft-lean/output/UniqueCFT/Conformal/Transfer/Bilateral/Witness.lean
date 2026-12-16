module

public import UniqueCFT.Conformal.Transfer.Bilateral.Limit
public import UniqueCFT.Lattice.Strip.Window.Single.Recovery
import Mathlib.Tactic.Positivity

/-! A single bulk reading for all pairs of normalized remote cylinders.
Both the witness subsequence and its local projection are chosen before
the exterior tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.Bilateral

open MeasureTheory Filter Metric Entropy Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer (TwoSided farAbove proxyBall)
open UniqueCFT.Transfer.Disk (inside outside)
open scoped Topology Matrix.Norms.L2Operator RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {S V : ℕ → Finset PlaneSite} {z : ℂ} {h C K : ℝ}
    {hs : ∀ n, S n ⊆ V n} {X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ}
    {x : Single.Plane μ →L[ℝ] Single.Plane μ}

theorem witness (hh : 0 < h) {hV : Germ.Exhausts a V}
    (hX : Single.Approximates r hs hV X x)
    (H : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, TwoSided ν (hs n) (X n)
      (inside a z h n) (outside a z h n) C K ε) :
    ∃ w ∈ lpMeas ℝ ℝ (localField (proxyBall z h)) 2 μ.toMeasure, ‖w‖ ≤ |C*K| + 1 ∧
      ∀ F G : Probe (farAbove z h),
        ⟪plane μ (F.value μ),x (plane μ (G.value μ))⟫ = ⟪w,F.product G μ⟫ := by
  obtain ⟨m,hm,W,hw,hb,he⟩ := select H
  obtain ⟨k,hk,w,hw',hb',ht⟩ := Single.local_weak_bounded (r.comp hm) z hh W hw hb
  refine ⟨w,hw',hb',fun F G => ?_⟩
  exact tendsto_nhds_unique ((estimate_limit r hh hX hm he F G).comp hk.tendsto_atTop)
    (ht (F.product_samples G (r.comp hm)) (F.product_mem G μ))

theorem probe_witness (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
        (r : UniqueCFT.Transfer.Realization ν p a μ) (z : ℂ) {h : ℝ}, 0 < h →
      ∀ x : Single.Plane μ →L[ℝ] Single.Plane μ, Single.FiniteClosure r (ball z h) x →
      ∃ w ∈ lpMeas ℝ ℝ (localField (proxyBall z h)) 2 μ.toMeasure, ‖w‖ ≤ C * (‖x‖ + 1) ∧
        ∀ F G : Probe (farAbove z h),
          ⟪plane μ (F.value μ),x (plane μ (G.value μ))⟫ = ⟪w,F.product G μ⟫ := by
  obtain ⟨C,hC,H⟩ := UniqueCFT.Transfer.two_sided_limit ν
  refine ⟨C + 1,hC.trans (le_add_of_nonneg_right zero_le_one),?_⟩
  intro p a μ r z t ht x hx
  let S := Likelihood.regionSites r.limit.1 (isBounded_closedBall (x := z) (r := t))
  have hw (n : ℕ) (i : PlaneSite) : i ∈ S n ↔ Likelihood.planarPoint (a n) i ∈ closedBall z t :=
    Likelihood.mem_regionSites r.limit.1 _ _ _
  have hwin : Single.Contains r S (ball z t) := by
    intro u hu
    refine .of_forall fun n i hi => (hw n i).mpr (ball_subset_closedBall ?_)
    exact hu (subset_closure ((u.mem_windowSites r.limit.1 n i).mp hi))
  obtain ⟨V,hs,hV⟩ := Germ.exists_exhaustion r.limit.1 S
  obtain ⟨X,hb,hX⟩ := Single.strong_closure r hs hV hwin hx
  have he := H r.limit.1 z ht hs hV (fun n i hi => (hw n i).mp hi) (by positivity) X hb
  obtain ⟨w,hw',hn,h⟩ := witness r ht hX he
  refine ⟨w,hw',hn.trans ?_,h⟩
  rw [abs_of_nonneg (mul_nonneg (zero_le_one.trans hC) (by positivity)), add_mul, one_mul]
  exact add_le_add le_rfl (le_add_of_nonneg_left (norm_nonneg x))

end UniqueCFT.StripWindow.Interior.Bilateral
end
