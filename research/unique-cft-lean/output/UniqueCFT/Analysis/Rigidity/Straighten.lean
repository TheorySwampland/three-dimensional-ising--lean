module

public import UniqueCFT.Analysis.Rigidity.Passage
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A controlled contraction and a short passage to the zero set
are invariant under local bi-Lipschitz changes of coordinates. This
allows the center estimate to be proved in coordinates adapted to the
zero set, without differentiating the change of variables twice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]
    {C D α : ℝ} {S : Set E}

def LocalContraction (v : E → ℝ) : Prop :=
  ∀ r > (0:ℝ), ∃ S ∈ 𝓝 (0:E), S ⊆ closedBall (0:E) r ∧
    Nonempty (ControlledCone S v) ∧ ∃ D > (0:ℝ), ∃ α ∈ Ioc (0:ℝ) 1, Passage S v D α

structure Straightens (F : E → E) : Prop where
  zero : F 0 = 0
  onto : map F (𝓝 0) = 𝓝 0
  bounds : ∃ C ≥ (1:ℝ), ∃ g : E → E, ∃ U ∈ 𝓝 (0:E), ∀ x ∈ U, g (F x) = x ∧
    ∀ y ∈ U, ‖F y-F x‖ ≤ C*‖y-x‖ ∧ ‖y-x‖ ≤ C*‖F y-F x‖

section Image

variable {E' : Type*} [NormedAddCommGroup E'] {F : E → E'} {g : E' → E} {v : E' → ℝ}

private def imageCone (q : ControlledCone S (v ∘ F)) (hv : ∀ x, 0 ≤ v x)
    (hz : F 0 = 0) (hs : 0 ∈ S) (hC : 1 ≤ C)
    (hb : ∀ x ∈ S, g (F x) = x ∧ ∀ y ∈ S, ‖F y-F x‖ ≤ C*‖y-x‖ ∧ ‖y-x‖ ≤ C*‖F y-F x‖) :
    ControlledCone (F '' S) v where
  path t x := F (q.path t (g x))
  C := C*q.C*C
  one := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC q.one) hC
  start := by
    rintro _ ⟨x,hx,rfl⟩
    rw [(hb x hx).1,q.start _ hx,hz]
  finish := by
    rintro _ ⟨x,hx,rfl⟩
    rw [(hb x hx).1,q.finish _ hx]
  stays := by
    rintro t ht _ ⟨x,hx,rfl⟩
    rw [(hb x hx).1]
    exact mem_image_of_mem _ (q.stays t ht x hx)
  height := by
    rintro t ht _ ⟨x,hx,rfl⟩
    rw [(hb x hx).1]
    have h : q.C ≤ C*q.C*C := (le_mul_of_one_le_left q.pos.le hC).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hC) q.pos.le) hC)
    exact (q.height t ht x hx).trans (mul_le_mul_of_nonneg_right h (hv _))
  speed := by
    rintro _ ⟨x,hx,rfl⟩ s hs' t ht
    rw [(hb x hx).1]
    have hc := zero_le_one.trans hC
    have hx' := ((hb 0 hs).2 x hx).2
    rw [hz,sub_zero,sub_zero] at hx'
    refine ((hb _ (q.stays t ht x hx)).2 _ (q.stays s hs' x hx)).1.trans ?_
    calc
      _ ≤ C*(q.C*‖x‖*|s-t|) := mul_le_mul_of_nonneg_left (q.speed x hx s hs' t ht) hc
      _ ≤ C*(q.C*(C*‖F x‖)*|s-t|) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' q.pos.le) (abs_nonneg _)) hc
      _ = _ := by ring
  space := by
    rintro t ht _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [(hb x hx).1,(hb y hy).1]
    have hc := zero_le_one.trans hC
    refine ((hb _ (q.stays t ht y hy)).2 _ (q.stays t ht x hx)).1.trans ?_
    calc
      _ ≤ C*(q.C*‖x-y‖) := mul_le_mul_of_nonneg_left (q.space t ht x hx y hy) hc
      _ ≤ C*(q.C*(C*‖F x-F y‖)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((hb y hy).2 x hx).2 q.pos.le) hc
      _ = _ := by ring

private theorem imagePassage (p : Passage S (v ∘ F) D α) (hv : ∀ x, 0 ≤ v x)
    (hm : map F (𝓝 0) = 𝓝 0) (hD : 0 < D) (hC : 1 ≤ C)
    (hb : ∀ x ∈ S, ∀ y ∈ S, ‖F y-F x‖ ≤ C*‖y-x‖) :
    Passage (F '' S) v (C*D) α := by
  unfold Passage
  rw [← hm,Filter.eventually_map]
  filter_upwards [p] with x hx
  obtain ⟨u,h₀,h₁,hs,hl⟩ := hx
  refine ⟨F ∘ u,by rw [Function.comp_apply,h₀],h₁,?_,?_⟩
  · intro t ht
    exact ⟨mem_image_of_mem _ (hs t ht).1,(hs t ht).2.trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hD.le hC) (hv _))⟩
  intro s hs' t ht
  refine (hb _ (hs t ht).1 _ (hs s hs').1).trans
    ((mul_le_mul_of_nonneg_left (hl s hs' t ht) (zero_le_one.trans hC)).trans_eq ?_)
  simp only [Function.comp_apply]
  ring

theorem LocalContraction.image_of_lipschitz (h : LocalContraction (v ∘ F))
    (hv : ∀ x, 0 ≤ v x) (hz : F 0 = 0) (hm : map F (𝓝 0) = 𝓝 0)
    (hC : 1 ≤ C) {U : Set E} (hU : U ∈ 𝓝 (0:E))
    (hb : ∀ x ∈ U, g (F x) = x ∧
      ∀ y ∈ U, ‖F y-F x‖ ≤ C*‖y-x‖ ∧ ‖y-x‖ ≤ C*‖F y-F x‖) :
    LocalContraction v := by
  intro r hr
  have hw : F ⁻¹' closedBall (0:E') r ∈ 𝓝 (0:E) := by
    rw [← Filter.mem_map,hm]
    exact closedBall_mem_nhds _ hr
  obtain ⟨s,hs,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hU hw)
  obtain ⟨T,hT,ht,⟨q⟩,D,hD,α,hα,hp⟩ := h s hs
  have hsub : T ⊆ U := fun _ hx => (hu (ht hx)).1
  refine ⟨F '' T,?_,image_subset_iff.mpr (fun _ hx => (hu (ht hx)).2),
    ⟨imageCone q hv hz (mem_of_mem_nhds hT) hC (g := g)
      (fun x hx => ⟨(hb _ (hsub hx)).1,fun y hy => (hb _ (hsub hx)).2 y (hsub hy)⟩)⟩,
    C*D,mul_pos (zero_lt_one.trans_le hC) hD,α,hα,
    imagePassage hp hv hm hD hC (fun x hx y hy => ((hb x (hsub hx)).2 y (hsub hy)).1)⟩
  rw [← hm,Filter.mem_map]
  exact mem_of_superset hT (subset_preimage_image _ _)

end Image

variable {F : E → E} {v : E → ℝ}

theorem LocalContraction.transport (h : LocalContraction (v ∘ F))
    (hv : ∀ x, 0 ≤ v x) (hf : Straightens F) : LocalContraction v := by
  obtain ⟨C,hC,g,U,hU,hb⟩ := hf.bounds
  exact h.image_of_lipschitz hv hf.zero hf.onto hC hU hb

variable [NormedSpace ℝ E]

theorem straightens_of_strict [CompleteSpace E] (hz : F 0 = 0)
    (hf : HasStrictFDerivAt F (ContinuousLinearMap.id ℝ E) 0) : Straightens F := by
  have hd : HasStrictFDerivAt F ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) 0 := hf
  obtain ⟨s,hs,h⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf.isLittleO.bound (show (0:ℝ) < 1/2 by norm_num))
  rw [← ball_prod_same] at h
  let g := hd.localInverse F (ContinuousLinearEquiv.refl ℝ E) 0
  have hg : ∀ᶠ x in 𝓝 (0:E), g (F x) = x := hd.eventually_left_inverse
  refine ⟨hz,hd.map_nhds_eq_of_equiv.trans (congrArg _ hz),2,by norm_num,g,
    ball (0:E) s ∩ {x | g (F x) = x},inter_mem (ball_mem_nhds _ hs) hg,?_⟩
  intro x hx
  refine ⟨hx.2,fun y hy => ?_⟩
  have he : ‖F y-F x-(y-x)‖ ≤ 1/2*‖y-x‖ := h (y,x) ⟨hy.1,hx.1⟩
  constructor
  · linarith only [norm_sub_norm_le (F y-F x) (y-x),he,norm_nonneg (y-x)]
  · rw [norm_sub_rev] at he
    linarith only [norm_sub_norm_le (y-x) (F y-F x),he]

end UniqueCFT.Rigidity
end
