module

public import UniqueCFT.Analysis.Rigidity.ContractionCompare
public import UniqueCFT.Analysis.Rigidity.RadialCase
import Mathlib.Tactic.Positivity

/-! Adjoining a nonsingular coordinate to the residual. The two
contractions run concurrently. A unit-speed straight segment in the
added direction uses the same power exponent as the first factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.LocalContraction

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] {v : E → ℝ}
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem add_norm (h : LocalContraction v) (hv : ∀ x, 0 ≤ v x) :
    LocalContraction (fun z : E × F => v z.1 + ‖z.2‖) := by
  intro r hr
  obtain ⟨S,hn,hs,⟨q⟩,D,hD,α,hα,hp⟩ := h r hr
  have ht : S ×ˢ closedBall (0:F) r ∈ 𝓝 ((0:E),(0:F)) := by
    rw [nhds_prod_eq]
    exact prod_mem_prod hn (closedBall_mem_nhds _ hr)
  have hw (x : F) (hx : x ∈ closedBall (0:F) r) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      s • x ∈ closedBall (0:F) r := by
    rw [mem_closedBall,dist_zero_right] at hx ⊢
    exact (TransverseOrder.norm_step hs _).trans hx
  refine ⟨S ×ˢ closedBall (0:F) r,ht,?_,?_,max D 1,hD.trans_le (le_max_left _ _),α,hα,?_⟩
  · rw [show (0 : E × F) = (0,0) from rfl,← closedBall_prod_same]
    exact Set.prod_mono hs Subset.rfl
  · refine ⟨⟨fun t z => (q.path t z.1,t • z.2),q.C,q.one,?_,?_,?_,?_,?_,?_⟩⟩
    · exact fun z hz => Prod.ext (q.start _ hz.1) (zero_smul _ _)
    · exact fun z hz => Prod.ext (q.finish _ hz.1) (one_smul _ _)
    · exact fun t ht z hz => ⟨q.stays t ht _ hz.1,hw _ hz.2 t ht⟩
    · intro t ht z hz
      rw [mul_add]
      exact add_le_add (q.height t ht _ hz.1)
        ((TransverseOrder.norm_step ht _).trans (le_mul_of_one_le_left (norm_nonneg _) q.one))
    · intro z hz s hs t ht
      refine norm_prod_le_iff.mpr ⟨(q.speed _ hz.1 s hs t ht).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_fst_le _) q.pos.le)
        (abs_nonneg _)),?_⟩
      change ‖s • z.2-t • z.2‖ ≤ _
      rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm |s-t|]
      exact mul_le_mul_of_nonneg_right ((norm_snd_le z).trans
        (le_mul_of_one_le_left (norm_nonneg _) q.one)) (abs_nonneg _)
    · intro t ht x hx y hy
      refine norm_prod_le_iff.mpr ⟨(q.space t ht _ hx.1 _ hy.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (x-y)) q.pos.le),?_⟩
      change ‖t • x.2-t • y.2‖ ≤ _
      rw [← smul_sub]
      exact (TransverseOrder.norm_step ht _).trans ((norm_snd_le (x-y)).trans
        (le_mul_of_one_le_left (norm_nonneg _) q.one))
  have h₁ : Tendsto Prod.fst (𝓝 ((0:E),(0:F))) (𝓝 (0:E)) := continuous_fst.tendsto _
  have h₂ : Tendsto Prod.snd (𝓝 ((0:E),(0:F))) (𝓝 (0:F)) := continuous_snd.tendsto _
  have hu : ∀ᶠ y in 𝓝 (0:F), ‖y‖ ≤ 1 :=
    continuous_norm.continuousAt.eventually (eventually_le_nhds (by simp))
  filter_upwards [h₁.eventually hp,h₂.eventually hu,ht] with z h hz hm
  obtain ⟨p,h₀,h₁,hm',hl⟩ := h
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1-t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine ⟨fun t => (p t,(1-t) • z.2),Prod.ext h₀ (by simp),by simp [h₁],?_,?_⟩
  · intro t ht
    refine ⟨⟨(hm' t ht).1,hw _ hm.2 _ (hd t ht)⟩,?_⟩
    rw [mul_add]
    exact add_le_add ((hm' t ht).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hv _)))
      ((TransverseOrder.norm_step (hd t ht) _).trans
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)))
  intro s hs t ht
  have h₃ := Real.rpow_le_rpow (hv z.1) (le_add_of_nonneg_right (norm_nonneg z.2)) hα.1.le
  have h₄ := Real.rpow_le_rpow (norm_nonneg z.2) (le_add_of_nonneg_left (hv z.1)) hα.1.le
  refine norm_prod_le_iff.mpr ⟨(hl s hs t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_left _ _) h₃ (Real.rpow_nonneg (hv _) _) (hD.le.trans (le_max_left _ _)))
    (abs_nonneg _)),?_⟩
  change ‖(1-s) • z.2-(1-t) • z.2‖ ≤ _
  rw [← sub_smul,sub_sub_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_sub_comm,mul_comm |s-t|]
  exact mul_le_mul_of_nonneg_right (((Real.self_le_rpow_of_le_one (norm_nonneg _) hz hα.2).trans
    h₄).trans (le_mul_of_one_le_left (Real.rpow_nonneg (add_nonneg (hv _) (norm_nonneg _)) _)
      (le_max_right _ _))) (abs_nonneg _)

end UniqueCFT.Rigidity.LocalContraction
end
