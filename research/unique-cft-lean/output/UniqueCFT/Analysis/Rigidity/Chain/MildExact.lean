module

public import UniqueCFT.Analysis.Rigidity.Chain.MildAdvance
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite list of vertices can be moved exactly even without a
continuous choice of velocities. First maximize the time reached
with positive slack. At the target time minimize the slack. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Filter Set Metric
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r ε C t h : ℝ} {F v : E → ℝ} {n : ℕ} {p q : ℕ → E}

namespace MildSpeed

theorem closed (hf : ∀ x ∈ closedBall (0:E) r, DifferentiableAt ℝ F x)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    IsClosed {z : ℝ × (ℕ → E) | Reach r F C n p (a z.1) (b z.1) z.2} := by
  refine isClosed_iff_forall_filter.mpr ?_
  intro z l hl hs hz
  have hu : ∀ᶠ y : ℝ × (ℕ → E) in l, Reach r F C n p (a y.1) (b y.1) y.2 :=
    le_principal_iff.mp hs
  have ht := ((ha.comp continuous_fst).tendsto z).mono_left hz
  have ht' := ((hb.comp continuous_fst).tendsto z).mono_left hz
  have hq (i : ℕ) : Tendsto (fun y : ℝ × (ℕ → E) => y.2 i) l (𝓝 (z.2 i)) :=
    (((continuous_apply i).comp continuous_snd).tendsto z).mono_left hz
  have hm (i : ℕ) : z.2 i ∈ closedBall (0:E) r :=
    isClosed_closedBall.mem_of_tendsto (hq i) (hu.mono fun _ h' => h'.inside i)
  refine ⟨hm,?_,?_,?_,?_⟩
  · intro i hi
    exact le_of_tendsto_of_tendsto ((hq i).norm.pow 2)
      ((tendsto_const_nhds.sub ((ht'.mul_const 7).div_const 8)).mul_const _)
      (hu.mono fun _ h' => h'.size i hi)
  · intro i hi
    exact le_of_tendsto_of_tendsto ((hq i).sub_const _).norm
      ((ht'.mul_const C).mul_const _) (hu.mono fun _ h' => h'.move i hi)
  · intro i hi
    exact le_of_tendsto_of_tendsto ((hf _ (hm i)).continuousAt.tendsto.comp (hq i))
      (tendsto_const_nhds.add (ht'.mul ht)) (hu.mono fun _ h' => h'.height i hi)
  intro i hi
  exact le_of_tendsto_of_tendsto (((hq (i+1)).sub (hq i)).norm.pow 2)
    (((tendsto_const_nhds.add ((ht'.mul_const 9).div_const 16)).mul_const _).add (ht'.mul ht))
    (hu.mono fun _ h' => h'.length i hi)

variable [ProperSpace E]

theorem compact (hf : ∀ x ∈ closedBall (0:E) r, DifferentiableAt ℝ F x)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    IsCompact {z : ℝ × (ℕ → E) | z.1 ∈ Icc 0 h ∧ Reach r F C n p (a z.1) (b z.1) z.2} := by
  have hk : IsCompact {q : ℕ → E | ∀ i, q i ∈ closedBall (0:E) r} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have hc : IsClosed {z : ℝ × (ℕ → E) | z.1 ∈ Icc 0 h} :=
    isClosed_Icc.preimage continuous_fst
  refine ((isCompact_Icc (a := 0) (b := h)).prod hk).of_isClosed_subset
    (hc.inter (closed hf ha hb)) ?_
  exact fun _ hy => ⟨hy.1,hy.2.inside⟩

theorem slack (hs : MildSpeed (closedBall (0:E) r) F C) (hc : 0 ≤ C)
    (hf : ∀ x ∈ closedBall (0:E) r, DifferentiableAt ℝ F x)
    (hp : ∀ i ≤ n, p i ∈ closedBall (0:E) r) (hε : 0 < ε) (ht : 0 < h) (hh : h ≤ 1/8) :
    ∃ q, Reach r F C n p ε h q := by
  let W := {z : ℝ × (ℕ → E) | z.1 ∈ Icc 0 h ∧ Reach r F C n p ε z.1 z.2}
  have hk : IsCompact W := compact hf (continuous_const (y := ε)) continuous_id
  obtain ⟨q,hq⟩ := start (F := F) (C := C) (ε := ε) hp
  have hm : (0,q) ∈ W := ⟨⟨le_rfl,ht.le⟩,hq⟩
  obtain ⟨⟨t,y⟩,⟨⟨ht₀,ht₁⟩,hy⟩,hmax⟩ := hk.exists_isMaxOn ⟨_,hm⟩ continuous_fst.continuousOn
  rcases (show t ≤ h from ht₁).eq_or_lt with he|he
  · exact ⟨y,he ▸ (show Reach r F C n p ε t y from hy)⟩
  obtain ⟨u,⟨hu,hu'⟩,z,hz⟩ := advance hs hc hf hp hε ht₀ he hh hy
  have hz' : (u,z) ∈ W := ⟨⟨le_trans ht₀ hu.le,hu'⟩,hz⟩
  exact (not_lt_of_ge (show u ≤ t from hmax hz') hu).elim

theorem exact_step (hs : MildSpeed (closedBall (0:E) r) F C) (hc : 0 ≤ C)
    (hf : ∀ x ∈ closedBall (0:E) r, DifferentiableAt ℝ F x)
    (hp : ∀ i ≤ n, p i ∈ closedBall (0:E) r) (ht : 0 < h) (hh : h ≤ 1/8) :
    ∃ q, Reach r F C n p 0 h q := by
  let W := {z : ℝ × (ℕ → E) | z.1 ∈ Icc 0 1 ∧ Reach r F C n p z.1 h z.2}
  have hk : IsCompact W := compact hf continuous_id (continuous_const (y := h))
  obtain ⟨q,hq⟩ := slack hs hc hf hp zero_lt_one ht hh
  have hm : (1,q) ∈ W := ⟨⟨zero_le_one,le_rfl⟩,hq⟩
  obtain ⟨⟨t,y⟩,⟨⟨ht₀,ht₁⟩,hy⟩,hmin⟩ := hk.exists_isMinOn ⟨_,hm⟩ continuous_fst.continuousOn
  rcases (show 0 ≤ t from ht₀).eq_or_lt with he|he
  · exact ⟨y,he.symm ▸ (show Reach r F C n p t h y from hy)⟩
  obtain ⟨z,hz⟩ := slack hs hc hf hp (half_pos he) ht hh
  have hz' : (t/2,z) ∈ W := ⟨⟨(half_pos he).le,(half_lt_self he).le.trans ht₁⟩,hz⟩
  exact (not_lt_of_ge (show t ≤ t/2 from hmin hz') (half_lt_self he)).elim

omit [ProperSpace E] [InnerProductSpace ℝ E] in
theorem size_shrink {x y : E} (_ht : 0 < h) (hh : h ≤ 1/8)
    (hy : ‖y‖^2 ≤ (1-h*7/8)*‖x‖^2) : ‖y‖ ≤ (1-h*7/16)*‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (norm_nonneg _))
  rw [mul_pow]
  exact hy.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg h]) (sq_nonneg _))

omit [ProperSpace E] [InnerProductSpace ℝ E] in
theorem edge_growth {x y : E} (ht : 0 < h) (_hh : h ≤ 1/8)
    (hy : ‖y‖^2 ≤ (1+h*9/16)*‖x‖^2) : ‖y‖ ≤ (1+h*9/32)*‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (norm_nonneg _))
  rw [mul_pow]
  exact hy.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg h]) (sq_nonneg _))

theorem step (hs : MildSpeed (closedBall (0:E) r) (fun x => v x^2) C) (hc : 0 ≤ C)
    (hv : ∀ x ∈ closedBall (0:E) r, 0 ≤ v x)
    (hf : ∀ x ∈ closedBall (0:E) r, DifferentiableAt ℝ (fun y => v y^2) x) :
    MildStep (closedBall (0:E) r) v C := by
  intro n p hp h ht hh
  obtain ⟨q,hq⟩ := hs.exact_step hc hf hp ht hh
  refine ⟨q,fun i hi => ⟨hq.inside i,size_shrink ht hh (hq.size i hi),?_,hq.move i hi⟩,
    fun i hi => edge_growth ht hh ?_⟩
  · apply le_of_sq_le_sq _ (hv _ (hp i hi))
    simpa only [mul_zero,add_zero] using hq.height i hi
  simpa only [mul_zero,add_zero] using hq.length i hi

end MildSpeed
end UniqueCFT.Rigidity.Chain
end
