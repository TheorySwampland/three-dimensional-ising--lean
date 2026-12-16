module

public import UniqueCFT.Lattice.Report.Restart.Curve
public import UniqueCFT.Analysis.FirstOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The secant bound is preserved by every analytic operation applied
to finitely many bounded readings. Only derivatives on a fixed compact
box enter the estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open QFTModel.Ising3D Metric
open scoped Classical

variable {I : Type} [Fintype I] {S : Finset RealTest} {C B M : ℝ}
    {U : TemperedField → I → ℝ} {F : (I → ℝ) → ℝ}

private theorem compact_error {K : Set (I → ℝ)} (hb : 0 ≤ B) (h : FirstOrder F K B)
    {u v w d : I → ℝ} (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K)
    {m s t : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ m)
    (h₁ : dist u v ≤ C * m * |s-t|) (h₂ : dist v w ≤ C * m * |t|)
    (h₃ : ‖u-v-(s-t) • d‖ ≤ C * m^2 * |s-t|) (hs : |s| ≤ 2) (ht : |t| ≤ 2) :
    |F u - F v - (s-t) * fderiv ℝ F w d| ≤ (B*C + 6*B*C^2)*m^2*|s-t| := by
  have he : F u - F v - (s-t) * fderiv ℝ F w d =
      (F u - F v - fderiv ℝ F v (u-v)) +
      (fderiv ℝ F v - fderiv ℝ F w) (u-v) + fderiv ℝ F w (u-v-(s-t) • d) := by
    rw [sub_apply,map_sub (fderiv ℝ F w) (u-v),map_smul,smul_eq_mul]
    ring
  have hu' := h₁.trans (mul_le_mul_of_nonneg_left
    ((abs_sub s t).trans (show |s|+|t| ≤ (4:ℝ) by linarith)) (mul_nonneg hc hm))
  have hv' := h₂.trans (mul_le_mul_of_nonneg_left ht (mul_nonneg hc hm))
  have hd : |(fderiv ℝ F v - fderiv ℝ F w) (u-v)| ≤
      B * (C*m*2) * (C*m*|s-t|) := by
    rw [← Real.norm_eq_abs]
    apply ((fderiv ℝ F v - fderiv ℝ F w).le_opNorm _).trans
    rw [← dist_eq_norm,← dist_eq_norm]
    exact mul_le_mul ((h.variation _ hw _ hv).trans
      (mul_le_mul_of_nonneg_left hv' hb)) h₁ dist_nonneg (by positivity)
  have hq : |fderiv ℝ F w (u-v-(s-t) • d)| ≤ B * (C * m^2 * |s-t|) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ F w).le_opNorm _).trans (mul_le_mul (h.bound _ hw) h₃ (norm_nonneg _) hb)
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) hq).trans
  have hp := (h.error _ hv _ hu).trans (mul_le_mul_of_nonneg_left
    (show dist u v ^ 2 ≤ C*m*4 * (C*m*|s-t|) by
      rw [sq]
      exact mul_le_mul hu' h₁ dist_nonneg (by positivity)) hb)
  exact (add_le_add (add_le_add hp hd) le_rfl).trans_eq (by ring)

theorem curve_compact (h : ∀ i, Curve (fun X => U X i) S C) (hc : 0 ≤ C)
    (hp : 0 ≤ M) (hM : ∀ X i, |U X i| ≤ M) (hf : ∀ z, AnalyticAt ℝ F z) :
    ∃ D, Curve (fun X => F (U X)) S D := by
  let K := closedBall (0 : I → ℝ) M
  have hk (X : TemperedField) : U X ∈ K := by
    unfold K
    rw [mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hp).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact hM X _
  obtain ⟨B,hb,hu⟩ := FirstOrder.of_analytic hf (isCompact_closedBall (0 : I → ℝ) M)
    (convex_closedBall _ _)
  refine ⟨B*C + 6*B*C^2,by positivity,?_,?_⟩
  · intro X Y
    rw [← Real.dist_eq]
    apply (hu.change _ (hk Y) _ (hk X)).trans
    have hd : dist (U X) (U Y) ≤ C * readSize S (X-Y) := by
      apply (dist_pi_le_iff (mul_nonneg hc (readSize_nonneg _ _))).mpr
      intro i
      rw [Real.dist_eq]
      exact (h i).change X Y
    apply (mul_le_mul_of_nonneg_left hd hb).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (readSize_nonneg _ _)
  intro X Y
  choose d hd using fun i => (h i).affine X Y
  refine ⟨fderiv ℝ F (U X) d,?_⟩
  intro s t hs ht
  have hn := readSize_nonneg S Y
  have ht' (a b : ℝ) :
      dist (U (X+a • Y)) (U (X+b • Y)) ≤ C * readSize S Y * |a-b| := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    rw [Real.dist_eq]
    exact (h i).line X Y a b
  have hz := ht' t 0
  rw [zero_smul,add_zero,sub_zero] at hz
  apply compact_error hb hu (hk _) (hk _) (hk _) hc hn (ht' s t) hz _ hs ht
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact hd i s t hs ht

theorem curve_compose (U : TemperedField → I → ℝ)
    (h : ∀ i, ∃ S C, Curve (fun X => U X i) S C)
    (hp : 0 ≤ M) (hM : ∀ X i, |U X i| ≤ M) (hf : ∀ z, AnalyticAt ℝ F z) :
    ∃ S D, Curve (fun X => F (U X)) S D := by
  choose S C hC using h
  let T := Finset.univ.biUnion S
  have ht (i : I) : S i ⊆ T :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩
  have hc (i : I) : C i ≤ ∑ j, C j :=
    Finset.single_le_sum (f := C) (fun j _ => (hC j).nonneg) (Finset.mem_univ _)
  exact ⟨T,curve_compact (fun i => (hC i).mono (ht i) (hc i))
    (Finset.sum_nonneg fun j _ => (hC j).nonneg) hp hM hf⟩

end UniqueCFT.Report.Restart
end
