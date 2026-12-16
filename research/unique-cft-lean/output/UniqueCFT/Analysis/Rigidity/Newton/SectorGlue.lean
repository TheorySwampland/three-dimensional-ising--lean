module

public import UniqueCFT.Analysis.Rigidity.Newton.SectorBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Joining the four paths. The angular discrepancy from ordinary
dilation vanishes linearly at either corner, so the space estimate
also holds across cuts and for any choice of chart on a diagonal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Sector

open Set Metric

def label (p : ℝ × ℝ) := (covers p).choose

def angle (p : ℝ × ℝ) := (covers p).choose_spec.choose

theorem angle_mem (p : ℝ × ℝ) : angle p ∈ Icc (-1:ℝ) 1 :=
  (covers p).choose_spec.choose_spec.1

theorem decode (p : ℝ × ℝ) : (label p).point ‖p‖ (angle p) = p :=
  (covers p).choose_spec.choose_spec.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E × (ℝ × ℝ) → ℝ} (f : ∀ i : Sector, Flow i v)
    {t C r d u w : ℝ} {i j : Sector} {y z : E}

private theorem cross_one (hC : ∀ i, (f i).C ≤ C) (h : i ≠ j)
    (hy : ‖y‖ < (f i).δ) (hr : r ∈ Icc (0:ℝ) (f i).δ)
    (hu : u ∈ Icc (-1:ℝ) 1) (hd : 0 ≤ d) (hw : w ∈ Icc (-1:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(f i).path t y r u - t • i.point r u‖ ≤ C*(2*‖i.point r u-j.point d w‖) :=
  ((f i).side y hy r hr u hu t ht).trans
    (mul_le_mul (hC _) (seam_gap h hr.1 hd hu hw)
      (mul_nonneg hr.1 (sub_nonneg.mpr (abs_le.mpr hu)))
      (zero_le_one.trans ((f i).one.trans (hC _))))

private theorem cross (hC : ∀ i, (f i).C ≤ C) (h : i ≠ j)
    (hy : ‖y‖ < (f i).δ) (hr : r ∈ Icc (0:ℝ) (f i).δ) (hu : u ∈ Icc (-1:ℝ) 1)
    (hz : ‖z‖ < (f j).δ) (hd : d ∈ Icc (0:ℝ) (f j).δ) (hw : w ∈ Icc (-1:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(f i).path t y r u - (f j).path t z d w‖ ≤
      (4*C+1)*‖i.point r u-j.point d w‖ := by
  have h₁ := cross_one f hC h hy hr hu hd.1 hw ht
  have h₂ := cross_one f hC h.symm hz hd hw hr.1 hu ht
  rw [norm_sub_rev (j.point d w),norm_sub_rev ((f j).path _ _ _ _)] at h₂
  have h₃ : ‖t • i.point r u - t • j.point d w‖ ≤ ‖i.point r u-j.point d w‖ := by
    rw [← smul_sub]
    exact scale_norm ht _
  have h₄ := dist_triangle ((f i).path t y r u) (t • i.point r u) ((f j).path t z d w)
  have h₅ := dist_triangle (t • i.point r u) (t • j.point d w) ((f j).path t z d w)
  simp only [dist_eq_norm] at h₄ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem joint (hC : ∀ i, (f i).C ≤ C)
    (hy : ‖y‖ < (f i).δ) (hr : r ∈ Icc (0:ℝ) (f i).δ) (hu : u ∈ Icc (-1:ℝ) 1)
    (hz : ‖z‖ < (f j).δ) (hd : d ∈ Icc (0:ℝ) (f j).δ) (hw : w ∈ Icc (-1:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(f i).path t y r u - (f j).path t z d w‖ ≤
      (4*C+1)*max ‖y-z‖ ‖i.point r u-j.point d w‖ := by
  have h₁ := (f i).one.trans (hC i)
  by_cases h : i = j
  · subst j
    exact ((f i).space y hy r hr u hu z hz d hd w hw t ht).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h₁,hC i])
        ((norm_nonneg _).trans (le_max_left _ _)))
  exact (cross f hC h hy hr hu hz hd hw ht).trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith only [h₁]))

def step (t : ℝ) (x : E × (ℝ × ℝ)) : E × (ℝ × ℝ) :=
  (t • x.1,(f (label x.2)).path t x.1 ‖x.2‖ (angle x.2))

variable {δ : ℝ} {x x' : E × (ℝ × ℝ)}

theorem step_args (hδ : ∀ i, δ ≤ (f i).δ) (hx : x ∈ ball 0 δ) (i : Sector) :
    ‖x.1‖ < (f i).δ ∧ ‖x.2‖ ∈ Icc (0:ℝ) (f i).δ := by
  rw [mem_ball,dist_zero_right] at hx
  exact ⟨((norm_fst_le x).trans_lt hx).trans_le (hδ i),norm_nonneg _,
    (norm_snd_le x).trans (hx.le.trans (hδ i))⟩

theorem step_norm (hδ : ∀ i, δ ≤ (f i).δ) (hx : x ∈ ball 0 δ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖step f t x‖ = t*‖x‖ := by
  obtain ⟨hy,hr⟩ := step_args f hδ hx (label x.2)
  rw [Prod.norm_def,step]
  dsimp only
  rw [(f _).norm _ hy _ hr _ (angle_mem x.2) _ ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,
    ← mul_max_of_nonneg _ _ ht.1]
  rfl

theorem step_space (hδ : ∀ i, δ ≤ (f i).δ) (hC : ∀ i, (f i).C ≤ C)
    (hx : x ∈ ball 0 δ) (hx' : x' ∈ ball 0 δ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖step f t x - step f t x'‖ ≤ (4*C+1)*‖x-x'‖ := by
  obtain ⟨hy,hr⟩ := step_args f hδ hx (label x.2)
  obtain ⟨hz,hd⟩ := step_args f hδ hx' (label x'.2)
  refine norm_prod_le_iff.mpr ⟨?_,?_⟩
  · change ‖t • x.1-t • x'.1‖ ≤ _
    rw [← smul_sub]
    exact (scale_norm ht _).trans ((norm_fst_le (x-x')).trans
      (le_mul_of_one_le_left (norm_nonneg _)
        (by linarith only [((f (label x.2)).one.trans (hC _))])))
  have h := joint f hC hy hr (angle_mem x.2) hz hd (angle_mem x'.2) ht
  rw [decode,decode] at h
  exact h

end UniqueCFT.Rigidity.Newton.Sector
end
