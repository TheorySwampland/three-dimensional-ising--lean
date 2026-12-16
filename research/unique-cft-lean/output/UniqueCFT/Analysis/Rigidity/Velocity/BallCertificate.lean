module

public import UniqueCFT.Analysis.Rigidity.Velocity.Separation
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite family of balls missing a closed convex target admits a
single probability distribution whose average squared violation is
strictly positive throughout the target. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric Filter Finset
open scoped Topology Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [Nonempty ι] {S : Set E} {c : ι → E} {r : ι → ℝ}

theorem ball_certificate (hc : Convex ℝ S) (hs : IsClosed S) (hr : ∀ i, 0 ≤ r i)
    (h : ¬∃ v ∈ S, ∀ i, ‖v-c i‖ ≤ r i) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      ∀ v ∈ S, (∑ i, p i * (r i)^2) < ∑ i, p i * ‖v-c i‖^2 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  by_cases hh : S.Nonempty
  swap
  · exact ⟨Pi.single i₀ 1,by intro i; simp [Pi.single_apply]; split <;> norm_num,
      by simp [Pi.single_apply],fun v hv => (hh ⟨v,hv⟩).elim⟩
  let f := fun v i => ‖v-c i‖^2 - (r i)^2
  let A : Set (ι → ℝ) := {z | ∃ v ∈ S, ∀ i, f v i ≤ z i}
  have ha : Convex ℝ A := by
    rintro z ⟨u,hu,hz⟩ w ⟨v,hv,hw⟩ a b ha hb he
    refine ⟨_,hc hu hv ha hb he,fun i => ?_⟩
    have hq := ((convexOn_dist (c i) hc).pow (fun _ _ => dist_nonneg) 2).2 hu hv ha hb he
    simp only [Pi.pow_apply,dist_eq_norm,smul_eq_mul] at hq
    change f _ i ≤ a*z i+b*w i
    have ht := mul_le_mul_of_nonneg_left (hz i) ha
    have hs' := mul_le_mul_of_nonneg_left (hw i) hb
    unfold f at ht hs' ⊢
    linarith only [ht,hs',hq,congrArg (fun z => z*(r i)^2) he]
  have hzero : (0 : ι → ℝ) ∉ closure A := by
    intro h'
    obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp h'
    change ∀ n, ∃ v ∈ S, ∀ i, f v i ≤ z n i at hz
    choose v hv hfu using hz
    have he : ∀ᶠ n in atTop, v n ∈ closedBall (c i₀) (r i₀+1) := by
      filter_upwards [(tendsto_pi_nhds.mp ht i₀).eventually_le_const (show (0:ι → ℝ) i₀ < 1
        from zero_lt_one)] with n hn
      rw [mem_closedBall,dist_eq_norm]
      apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (hr _) zero_le_one)).mp
      have hd := (hfu n i₀).trans hn
      unfold f at hd
      linarith only [hd,hr i₀]
    obtain ⟨w,_,s,hsub,hlim⟩ :=
      (isCompact_closedBall _ _).tendsto_subseq' he.frequently
    refine h ⟨w,hs.mem_of_tendsto hlim (Eventually.of_forall (fun n => hv (s n))),fun i => ?_⟩
    have hl : Tendsto (fun n => f (v (s n)) i) atTop (𝓝 (f w i)) :=
      (((hlim.sub_const (c i)).norm.pow 2).sub_const _)
    have ht' : f w i ≤ 0 := le_of_tendsto_of_tendsto hl
      ((tendsto_pi_nhds.mp ht i).comp hsub.tendsto_atTop) (Eventually.of_forall fun n => hfu (s n) i)
    exact (sq_le_sq₀ (norm_nonneg _) (hr _)).mp (sub_nonpos.mp ht')
  obtain ⟨L,t,h₀,hl⟩ := geometric_hahn_banach_point_closed ha.closure isClosed_closure hzero
  rw [map_zero] at h₀
  let e := fun i : ι => (Pi.single i 1 : ι → ℝ)
  let w := fun i => L (e i)
  have hw (i) : 0 ≤ w i := by
    obtain ⟨v,hv⟩ := hh
    by_contra! hn
    let a := -L (f v)/w i
    have hp := h₀.trans (hl (f v) (subset_closure ⟨v,hv,fun _ => le_rfl⟩))
    have ha' : 0 ≤ a := div_nonneg_of_nonpos (neg_nonpos.mpr hp.le) hn.le
    have hi : f v + a • e i ∈ A := by
      refine ⟨v,hv,fun j => le_add_of_nonneg_right ?_⟩
      change 0 ≤ a * e i j
      apply mul_nonneg ha'
      simp [e,Pi.single_apply]
      split <;> norm_num
    have hq := h₀.trans (hl _ (subset_closure hi))
    rw [map_add,map_smul,smul_eq_mul,show a * L (e i) = -L (f v) from
      div_mul_cancel₀ _ hn.ne,add_neg_cancel] at hq
    exact hq.false
  have hpos (v : E) (hv : v ∈ S) : 0 < ∑ i, w i*f v i := by
    have hq := h₀.trans (hl (f v) (subset_closure ⟨v,hv,fun _ => le_rfl⟩))
    have he : ∑ i, f v i • e i = f v := by
      funext i
      simp [e,Pi.single_apply]
    rw [← he,map_sum] at hq
    simpa only [w,map_smul,smul_eq_mul,mul_comm] using hq
  have ht : 0 < ∑ i, w i := by
    obtain ⟨v,hv⟩ := hh
    by_contra! hn
    have hz : ∀ i, w i = 0 := fun i => le_antisymm
      ((single_le_sum (fun j _ => hw j) (mem_univ i)).trans hn) (hw i)
    simpa [hz] using hpos v hv
  refine ⟨fun i => w i/(∑ j, w j),fun i => div_nonneg (hw i) ht.le,?_,?_⟩
  · rw [← sum_div,div_self ht.ne']
  intro v hv
  have hp := div_pos (hpos v hv) ht
  simpa only [f,mul_sub,sum_sub_distrib,sub_div,div_mul_eq_mul_div,← sum_div,sub_pos] using hp

end UniqueCFT.Rigidity.Velocity
end
