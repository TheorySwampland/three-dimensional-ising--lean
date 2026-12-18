module

public import StressTensor.Primary.Step
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A one-dimensional comparison for moving pair centers. Pointwise
convergence suffices. The category argument only fixes the sign and a
strict margin on a smaller interval. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary

open Filter Set TopologicalSpace
open scoped Topology

variable {s : ℝ} {P : ℝ → Prop} {F G : ℝ → ℝ → ℝ} {L M : ℝ → ℝ}

/-- Continuity is only needed at fixed positive aperture, locally
uniformly in the location of the center. -/
def SliceContinuous (F : ℝ → ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 (s, (0:ℝ)), 0 < z.2 → ContinuousAt (fun x => F x z.2) z.1

private theorem common_interval {a b : ℝ}
    (hf : SliceContinuous F s) (hg : SliceContinuous G s)
    (he : ∀ᶠ x in 𝓝 s, P x ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), a ≤ F x t ∧ G x t ≤ b) :
    ∃ u : ℝ, ∀ᶠ z in 𝓝 (u,(0:ℝ)), P z.1 ∧ (0 < z.2 → a ≤ F z.1 z.2 ∧ G z.1 z.2 ≤ b) := by
  obtain ⟨U,V,hU,hs,hV,h0,hUV⟩ := mem_nhds_prod_iff'.mp (hf.and hg)
  obtain ⟨W,hW,hWo,hsW⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hs) he)
  have : Nonempty W := ⟨⟨s,hsW⟩⟩
  have : BaireSpace W := hWo.baireSpace
  let D (n : ℕ) := {x : W | ∀ t ∈ V, 0 < t → t < 1/((n:ℝ)+1) →
    a ≤ F x t ∧ G x t ≤ b}
  have closed (n) : IsClosed (D n) := by
    simp only [D, ofPred_forall, ofPred_and]
    refine isClosed_iInter fun t => isClosed_iInter fun ht =>
      isClosed_iInter fun hp => isClosed_iInter fun _ => IsClosed.inter
        (isClosed_le continuous_const ?_) (isClosed_le ?_ continuous_const)
    · exact continuous_iff_continuousAt.mpr fun x =>
        ((hUV (a := (x.val,t)) ⟨(hW x.property).1,ht⟩).1 hp).comp (f := Subtype.val) (x := x) continuous_subtypeVal.continuousAt
    · exact continuous_iff_continuousAt.mpr fun x =>
        ((hUV (a := (x.val,t)) ⟨(hW x.property).1,ht⟩).2 hp).comp (f := Subtype.val) (x := x) continuous_subtypeVal.continuousAt
  have cover : ⋃ i, D i = univ := by
    refine eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hW x.property).2.2
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    exact mem_iUnion.mpr ⟨n, fun t _ hp ht => h ⟨hp, ht.trans hn⟩⟩
  obtain ⟨n,x,hx⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  let J := Subtype.val '' interior (D n)
  have hJ : J ∈ 𝓝 x.val := (hWo.isOpenMap_subtypeVal _ isOpen_interior).mem_nhds ⟨x,hx,rfl⟩
  refine ⟨x,mem_nhds_prod_iff.mpr ⟨J,hJ,V ∩ Iio (1/((n:ℝ)+1)),
    inter_mem (hV.mem_nhds h0) (Iio_mem_nhds (by positivity)), ?_⟩⟩
  rintro ⟨y,t⟩ ⟨⟨v,hv,rfl⟩,ht,ht'⟩
  exact ⟨(hW v.property).2.1,fun hp => interior_subset hv t ht hp ht'⟩

/-- The displaced-center reading and the common-center reading. -/
def wide (F G : ℝ → ℝ → ℝ) (s t : ℝ) :=
  (F (s/(1-t^2)) t - G (s/(1+t^2)) t) / t^3

def same (F G : ℝ → ℝ → ℝ) (s t : ℝ) := (F s t - G s t) / t^3

theorem SliceContinuous.compare (hf : SliceContinuous F s) (hg : SliceContinuous G s) :
    SliceContinuous (wide F G) s ∧ SliceContinuous (same F G) s := by
  have h₁ : Tendsto (fun z : ℝ × ℝ => (z.1/(1-z.2^2),z.2)) (𝓝 (s,0)) (𝓝 (s,0)) := by
    have hc : ContinuousAt (fun z : ℝ × ℝ => (z.1/(1-z.2^2),z.2)) (s,0) := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto
  have h₂ : Tendsto (fun z : ℝ × ℝ => (z.1/(1+z.2^2),z.2)) (𝓝 (s,0)) (𝓝 (s,0)) := by
    have hc : ContinuousAt (fun z : ℝ × ℝ => (z.1/(1+z.2^2),z.2)) (s,0) := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto
  constructor
  · filter_upwards [h₁.eventually hf, h₂.eventually hg] with z hF hG hp
    exact (((hF hp).comp (f := fun x => x/(1-z.2^2)) (x := z.1) (by fun_prop)).sub
      ((hG hp).comp (f := fun x => x/(1+z.2^2)) (x := z.1) (by fun_prop))).div_const _
  filter_upwards [hf,hg] with z hF hG hp
  exact ((hF hp).sub (hG hp)).div_const _

private theorem limit_le (hs : 0 < s) (hf : SliceContinuous F s) (hg : SliceContinuous G s)
    (hL : ContinuousAt L s) (hM : ContinuousAt M s)
    (hw : ∀ᶠ x in 𝓝 s, Tendsto (wide F G x) (𝓝[>] 0) (𝓝 (L x)))
    (hu : ∀ᶠ x in 𝓝 s, Tendsto (same F G x) (𝓝[>] 0) (𝓝 (M x)))
    (hz : ∀ᶠ x in 𝓝 s, Tendsto (fun t => F x t / t) (𝓝[>] 0) (𝓝 0)) :
    L s ≤ M s := by
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_between h
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  let P (x : ℝ) := 0 < x ∧ Tendsto (fun t => F x t / t) (𝓝[>] 0) (𝓝 0)
  have he : ∀ᶠ x in 𝓝 s, P x ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), a ≤ wide F G x t ∧ same F G x t ≤ b := by
    filter_upwards [Ioi_mem_nhds hs, hz, hw, hu, hL.eventually_const_lt ha',
      hM.eventually_lt_const hb] with x hx hx₀ hxw hxu hx₁ hx₂
    exact ⟨⟨hx,hx₀⟩,(hxw.eventually_const_le hx₁).and (hxu.eventually_le_const hx₂)⟩
  obtain ⟨u,hu'⟩ := common_interval (hf.compare hg).1 (hf.compare hg).2 he
  have h₂ : Tendsto (fun z : ℝ × ℝ => (z.1/(1+z.2^2),z.2)) (𝓝 (u,0)) (𝓝 (u,0)) := by
    have hc : ContinuousAt (fun z : ℝ × ℝ => (z.1/(1+z.2^2),z.2)) (u,0) := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto
  obtain ⟨U,V,hU,hx,hV,h₀,hprod⟩ := mem_nhds_prod_iff'.mp (hu'.and (h₂.eventually hu'))
  obtain ⟨v,hv,hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (show U ∈ 𝓝[>] u from mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx))
  obtain ⟨w,hw₁,hw₂⟩ := exists_between hv
  have hP (y) (hy : y ∈ U) : P y := (hprod (a := (y,0)) ⟨hy,h₀⟩).1.1
  apply no_positive_step (hP u hx).1 hw₁ (sub_pos.mpr hb') (hP u hx).2
    (hP w (hv' ⟨hw₁,hw₂⟩)).2
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hV.mem_nhds h₀)] with t ht ht' y hy
  have hy' : y ∈ U := by
    rcases hy.1.eq_or_lt with heq|hlt
    · exact heq ▸ hx
    exact hv' ⟨hlt,hy.2.trans_lt hw₂⟩
  have h₁ := (hprod (a := (y,t)) ⟨hy',ht'⟩).1.2 ht |>.1
  have h₂' := (hprod (a := (y,t)) ⟨hy',ht'⟩).2.2 ht |>.2
  have htp : 0 < t^3 := pow_pos (show 0 < t from ht) _
  have h₃ := (le_div_iff₀ htp).mp h₁
  have h₄ := (div_le_iff₀ htp).mp h₂'
  dsimp only at h₃ h₄
  linarith only [h₃,h₄]

/-- Changing the two centers in opposite directions by order t² cannot
alter the cubic difference when the centered reading is pointwise o(t). -/
theorem aperture_comparison (hs : 0 < s) (hf : SliceContinuous F s) (hg : SliceContinuous G s)
    (hL : ContinuousAt L s) (hM : ContinuousAt M s)
    (hw : ∀ᶠ x in 𝓝 s, Tendsto (wide F G x) (𝓝[>] 0) (𝓝 (L x)))
    (hu : ∀ᶠ x in 𝓝 s, Tendsto (same F G x) (𝓝[>] 0) (𝓝 (M x)))
    (hz : ∀ᶠ x in 𝓝 s, Tendsto (fun t => F x t / t) (𝓝[>] 0) (𝓝 0)) :
    L s = M s := by
  refine le_antisymm (limit_le hs hf hg hL hM hw hu hz) ?_
  have ha : -L s ≤ -M s := by
    refine limit_le (F := fun x t => -F x t) (G := fun x t => -G x t)
      (L := fun x => -L x) (M := fun x => -M x) hs ?_ ?_ hL.neg hM.neg ?_ ?_ ?_
    · exact hf.mono fun _ h hp => (h hp).neg
    · exact hg.mono fun _ h hp => (h hp).neg
    · filter_upwards [hw] with x hx
      exact hx.neg.congr fun t => by simp only [wide,neg_sub_neg, ← neg_div, neg_sub]
    · filter_upwards [hu] with x hx
      exact hx.neg.congr fun t => by simp only [same,neg_sub_neg, ← neg_div, neg_sub]
    · filter_upwards [hz] with x hx
      simpa only [neg_div,neg_zero] using hx.neg
  exact neg_le_neg_iff.mp ha

end StressTensor.Primary
end
