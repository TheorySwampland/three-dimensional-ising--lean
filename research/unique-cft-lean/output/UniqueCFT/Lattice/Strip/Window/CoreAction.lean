module

public import UniqueCFT.Entropy.Kosaki.Coupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strong action from scalar estimates on a dense set. The approximating
vector may depend both on the accuracy and on the lattice. Symmetry of
the limit follows from symmetry of the approximating actions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter
open scoped Topology
open Kosaki ContinuousLinearMap
open scoped RealInnerProductSpace

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    [∀ n, CompleteSpace (H n)]
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (C : HilbertCoupling H E G) {Y : ∀ n, H n →L[ℝ] H n} {y : E →L[ℝ] E}

theorem action_of_dense {D : Set E} (hd : Dense D) (hb : ∀ n, ‖Y n‖ ≤ 1)
    (h : ∀ b ∈ D, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∃ v : H n,
      dist (C.observation n v) (C.limit b) < η ∧
      dist (C.observation n (Y n v)) (C.limit (y b)) < η) :
    StrongAction (StrongApproximation C.compare) Y y := by
  refine ⟨⟨1, hb⟩, fun u a hu => C.strong_of_tendsto ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (‖y‖ + 4)
  have hη : 0 < η := by
    unfold η
    positivity
  have he : (‖y‖ + 4) * η = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨b, hba, hbd⟩ := Metric.dense_iff.mp hd a η hη
  change dist b a < η at hba
  filter_upwards [h b hbd _ hη, Metric.tendsto_nhds.mp (C.strong_iff.mp hu) _ hη]
    with n hn ha
  obtain ⟨v, hv, hY⟩ := hn
  have hu' : dist (u n) v < 3 * η := by
    rw [← (C.observation n).dist_map]
    have h₁ := dist_triangle (C.observation n (u n)) (C.limit a) (C.observation n v)
    have h₂ := dist_triangle (C.observation n v) (C.limit b) (C.limit a)
    rw [C.limit.dist_map] at h₂
    rw [dist_comm (C.limit a)] at h₁
    linarith only [ha, hba, hv, h₁, h₂]
  have h₁ := dist_triangle (C.observation n (Y n (u n))) (C.observation n (Y n v))
    (C.limit (y a))
  have h₂ := dist_triangle (C.observation n (Y n v)) (C.limit (y b)) (C.limit (y a))
  rw [(C.observation n).dist_map] at h₁
  rw [C.limit.dist_map] at h₂
  have h₃ := ((Y n).dist_le_opNorm (u n) v).trans
    (mul_le_of_le_one_left dist_nonneg (hb n))
  have h₄ := (y.dist_le_opNorm b a).trans (mul_le_mul_of_nonneg_left hba.le (norm_nonneg _))
  linarith only [he, hu', hY, h₁, h₂, h₃, h₄]

variable [CompleteSpace E]

theorem adjoint_action (hy : StrongAction (StrongApproximation C.compare) Y y)
    (ha : ∀ n, adjoint (Y n) = Y n) :
    StrongAction (StrongApproximation C.compare) (fun n => adjoint (Y n)) (adjoint y) := by
  have hs : adjoint y = y := by
    apply ContinuousLinearMap.ext
    intro a
    apply ext_inner_left ℝ
    intro b
    rw [adjoint_inner_right]
    have hp := StrongApproximation.pair C.contractive C.asymptotic_inner
    have hb := StrongApproximation.self C.compare b
    have ht := StrongApproximation.self C.compare a
    refine tendsto_nhds_unique ((hp _ _ _ _ (hy.act _ _ hb) ht).congr fun n => ?_)
      (hp _ _ _ _ hb (hy.act _ _ ht))
    exact (adjoint_inner_right (Y n) _ _).symm.trans
      (congrArg (fun f : H n →L[ℝ] H n => ⟪C.compare n b, f (C.compare n a)⟫) (ha n))
  simpa only [ha, hs] using hy

end UniqueCFT.StripWindow
end
