module

public import UniqueCFT.Analysis.Rigidity.Newton.SectorGlue
import Mathlib.Tactic.Linarith

/-! The least of the four radii gives one ball supporting both the
controlled cone and the short passage. The latter uses the smallest
exponent, so no continuity in the choice of its final track is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Sector

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E × (ℝ × ℝ) → ℝ} (f : ∀ i : Sector, Flow i v) {δ C β : ℝ}

def cone (hv : ∀ x, 0 ≤ v x) (hδ : ∀ i, δ ≤ (f i).δ) (hC : ∀ i, (f i).C ≤ C) :
    ControlledCone (ball 0 δ) v where
  path := step f
  C := 4*C+1
  one := by linarith only [(f (false,false)).one.trans (hC _)]
  start := by
    intro x hx
    exact norm_eq_zero.mp ((step_norm f hδ hx (left_mem_Icc.mpr zero_le_one)).trans
      (zero_mul _))
  finish := by
    intro x _
    exact Prod.ext (one_smul _ x.1) (((f _).finish _ _ _).trans (decode x.2))
  stays := by
    intro t ht x hx
    rw [mem_ball,dist_zero_right,step_norm f hδ hx ht]
    rw [mem_ball,dist_zero_right] at hx
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx
  height := by
    intro t ht x hx
    obtain ⟨hy,hr⟩ := step_args f hδ hx (label x.2)
    have hh := (f _).height _ hy _ hr _ (angle_mem x.2) _ ht
    rw [decode,Prod.mk.eta] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (by linarith only [(f (label x.2)).one,hC (label x.2)]) (hv _))
  speed := by
    intro x hx s hs t ht
    obtain ⟨hy,hr⟩ := step_args f hδ hx (label x.2)
    have hc := (f (label x.2)).one
    have hd := hC (label x.2)
    refine norm_prod_le_iff.mpr ⟨?_,?_⟩
    · change ‖s • x.1-t • x.1‖ ≤ _
      rw [scale_diff]
      exact mul_le_mul_of_nonneg_right ((norm_fst_le x).trans
        (le_mul_of_one_le_left (norm_nonneg _) (by linarith only [hc,hd]))) (abs_nonneg _)
    exact ((f _).speed _ hy _ hr _ (angle_mem x.2) _ hs _ ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hc,hd]) (norm_nonneg x)) (abs_nonneg _))
  space := fun _ ht _ hx _ hy => step_space f hδ hC hx hy ht

theorem passage (hv : ∀ x, 0 ≤ v x) (hd : 0 < δ) (hδ : ∀ i, δ ≤ (f i).δ)
    (hC : ∀ i, (f i).C ≤ C) (hβ : ∀ i, β ∈ Ioc (0:ℝ) (f i).α) :
    Passage (ball 0 δ) v C β := by
  filter_upwards [ball_mem_nhds (0 : E × (ℝ × ℝ)) hd] with x hx
  obtain ⟨hy,hr⟩ := step_args f hδ hx (label x.2)
  have he := (f _).escape _ hy _ hr _ (angle_mem x.2) _ (hβ _)
  rw [decode] at he
  obtain ⟨q,h₀,h₁,hm,hl⟩ := he
  refine ⟨fun t => (x.1,q t),Prod.ext rfl h₀,h₁,?_,?_⟩
  · intro t ht
    refine ⟨?_,(hm t ht).2.trans (mul_le_mul_of_nonneg_right (hC _) (hv x))⟩
    rw [mem_ball,dist_zero_right,Prod.norm_def] at hx ⊢
    exact (max_le_max le_rfl (hm t ht).1).trans_lt hx
  intro s hs t ht
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_right (norm_nonneg _)]
  exact (hl s hs t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hC _) (Real.rpow_nonneg (hv x) _)) (abs_nonneg _))

private theorem common_lower (g : Sector → ℝ) (hg : ∀ i, 0 < g i) :
    ∃ d > (0:ℝ), ∀ i, d ≤ g i := by
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  exact ⟨g i,hg i,fun j => he ▸ Finset.inf'_le g (Finset.mem_univ j)⟩

include f in
theorem contraction (hv : ∀ x, 0 ≤ v x) : LocalContraction v := by
  obtain ⟨δ,hd,hδ⟩ := common_lower (fun i => (f i).δ) (fun i => (f i).pos)
  obtain ⟨β,hp,hβ⟩ := common_lower (fun i => (f i).α) (fun i => (f i).power.1)
  let C := Finset.univ.sup' Finset.univ_nonempty (fun i => (f i).C)
  have hC (i) : (f i).C ≤ C := Finset.le_sup' (fun i => (f i).C) (Finset.mem_univ i)
  have h₁ := (f (false,false)).one.trans (hC _)
  have h₂ := (hβ (false,false)).trans (f _).power.2
  intro r hr
  have hs := lt_min hd hr
  have hu (i) := (min_le_left δ r).trans (hδ i)
  exact ⟨ball 0 (min δ r),ball_mem_nhds _ hs,
    (ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall,⟨cone f hv hu hC⟩,
    C,zero_lt_one.trans_le h₁,β,⟨hp,h₂⟩,passage f hv hs hu hC (fun i => ⟨hp,hβ i⟩)⟩

end UniqueCFT.Rigidity.Newton.Sector
end
