module

public import UniqueCFT.Entropy.Kosaki.Tensor
public import UniqueCFT.Entropy.Kosaki.Coupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Checking the action of uniformly bounded moving operators on a
total tensor family. The approximating inputs can be chosen separately
for each elementary tensor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Set
open scoped RealInnerProductSpace Topology TensorProduct

namespace TensorModel

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    [∀ n, CompleteSpace (H n)] (M : TensorModel E F) (C : HilbertCoupling H F G)
    {Y : ∀ n, H n →L[ℝ] H n} {y : F →L[ℝ] F}

theorem strong_of_pair {K : ℝ} (hb : ∀ n, ‖Y n‖ ≤ K)
    (h : ∀ x z, ∃ u : ∀ n, H n,
      StrongApproximation C.compare u (M.pair x z) ∧
      StrongApproximation C.compare (fun n => Y n (u n)) (y (M.pair x z))) :
    StrongAction (StrongApproximation C.compare) Y y := by
  let D := Submodule.span ℝ {w | ∃ x z, w = M.pair x z}
  have hd : Dense (D : Set F) := Submodule.dense_iff_topologicalClosure_eq_top.mpr M.total
  have he (b : F) (hD : b ∈ D) : ∃ u : ∀ n, H n,
      Tendsto (fun n => C.observation n (u n)) atTop (𝓝 (C.limit b)) ∧
      Tendsto (fun n => C.observation n (Y n (u n))) atTop (𝓝 (C.limit (y b))) := by
    induction hD using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨x,z,rfl⟩ := hb
      obtain ⟨u,hu,hv⟩ := h x z
      exact ⟨u,C.strong_iff.mp hu,C.strong_iff.mp hv⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨u,hu,hu'⟩ := ha
      obtain ⟨v,hv,hv'⟩ := hb
      exact ⟨u+v, by simpa only [Pi.add_apply,map_add] using hu.add hv,
        by simpa only [Pi.add_apply,map_add] using hu'.add hv'⟩
    | smul r _ _ ha =>
      obtain ⟨u,hu,hu'⟩ := ha
      exact ⟨r • u, by simpa only [Pi.smul_apply,map_smul] using hu.const_smul r,
        by simpa only [Pi.smul_apply,map_smul] using hu'.const_smul r⟩
  refine ⟨⟨K,hb⟩,fun u a hu => C.strong_of_tendsto ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hK := (norm_nonneg _).trans (hb 0)
  let δ := ε / (3*K + ‖y‖ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hh : (3*K + ‖y‖ + 1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨b,hba,hD⟩ := Metric.dense_iff.mp hd a δ hδ
  change dist b a < δ at hba
  obtain ⟨v,hv,hv'⟩ := he b hD
  filter_upwards [Metric.tendsto_nhds.mp (C.strong_iff.mp hu) δ hδ,
    Metric.tendsto_nhds.mp hv δ hδ,Metric.tendsto_nhds.mp hv' δ hδ]
    with n h₁ h₂ h₃
  have huv : dist (u n) (v n) < 3 * δ := by
    rw [← (C.observation n).dist_map]
    have hl := dist_triangle4_right (C.observation n (u n)) (C.observation n (v n))
      (C.limit a) (C.limit b)
    rw [C.limit.dist_map,dist_comm a b] at hl
    linarith only [h₁,h₂,hba,hl]
  have hy := ((Y n).dist_le_opNorm (u n) (v n)).trans
    (mul_le_mul (hb n) huv.le dist_nonneg hK)
  have hl := dist_triangle (C.observation n (Y n (u n))) (C.observation n (Y n (v n)))
    (C.limit (y a))
  have hr := dist_triangle (C.observation n (Y n (v n))) (C.limit (y b)) (C.limit (y a))
  rw [(C.observation n).dist_map] at hl
  rw [C.limit.dist_map] at hr
  have hya := (y.dist_le_opNorm b a).trans (mul_le_mul_of_nonneg_left hba.le (norm_nonneg _))
  linarith only [h₃,hy,hl,hr,hya,hh]

end TensorModel
end UniqueCFT.Entropy.Kosaki
end

