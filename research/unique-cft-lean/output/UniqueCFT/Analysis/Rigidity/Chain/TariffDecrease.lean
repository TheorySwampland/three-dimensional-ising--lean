module

public import UniqueCFT.Analysis.Rigidity.Chain.TariffVelocity
public import UniqueCFT.Analysis.Rigidity.Chain.TariffEnd
public import UniqueCFT.Analysis.Rigidity.Chain.TariffFee
public import UniqueCFT.Analysis.Rigidity.Chain.TariffEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All first-variation bounds on a single ball. The logarithmic
slope threshold is chosen large enough that the edge fee covers
the oscillation of the one-form. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Metric Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β ε K M r : ℝ} {f U : E → E} {ω : Form E}

theorem ball_stays {x u : E} (hx : x ∈ closedBall (0:E) r)
    (h : ‖x‖ = r → 0 < ⟪x,u⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x - t • u ∈ closedBall (0:E) r := by
  have hx' := mem_closedBall_zero_iff.mp hx
  rcases hx'.eq_or_lt with he|hi
  · have hp : 0 < 2*⟪x,u⟫ := mul_pos two_pos (h he)
    have hs : ∀ᶠ t : ℝ in 𝓝 0, t*‖u‖^2 < 2*⟪x,u⟫ :=
      (continuousAt_id.mul continuousAt_const).eventually (gt_mem_nhds (by simpa using hp))
    filter_upwards [self_mem_nhdsWithin,hs.filter_mono nhdsWithin_le_nhds] with t ht ht'
    have ht₀ : 0 < t := ht
    rw [mem_closedBall_zero_iff,← he]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul_of_nonneg ht₀.le]
    linarith only [mul_lt_mul_of_pos_left ht' ht₀]
  have hc : Tendsto (fun t : ℝ => x-t • u) (𝓝 0) (𝓝 x) := by
    have hg : Continuous (fun t : ℝ => x-t • u) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    exact hg.tendsto' _ _ (by simp)
  exact ((hc.norm.eventually (gt_mem_nhds hi)).mono
    (fun _ ht => mem_closedBall_zero_iff.mpr ht.le)).filter_mono nhdsWithin_le_nhds

theorem decrease (hβ : β ∈ Ioo (0:ℝ) 1) (he : 0 < ε)
    (hk : 1 ≤ K) (hM : 8 ≤ M) (hpay : K*(4+(K+1)*1) ≤ ε*M/16)
    (hf : ∀ x ∈ closedBall (0:E) r, DifferentiableAt ℝ f x)
    (hh : ∀ x ∈ closedBall (0:E) r,
      DifferentiableAt ℝ ω x ∧ ‖ω x‖ ≤ K*‖f x‖ ∧
      (∀ u v, |fderiv ℝ ω x u v - fderiv ℝ ω x v u| ≤
        2*(K*‖f x‖)*‖u‖*‖v‖) ∧
      ∀ y ∈ closedBall (0:E) r, ‖f x-f y‖ ≤ K*‖y-x‖ ∧
        ‖fderiv ℝ ω x-fderiv ℝ ω y‖ ≤ K*(‖f x‖+‖f y‖+‖y-x‖))
    (hU : Directions β M r (fun x => ‖f x‖) ω U) :
    Decrease (closedBall (0:E) r) β ε (fun x => ‖f x‖) ω U (K*(4+(K+1)*1)) := by
  have hm : 0 < M := lt_of_lt_of_le (by norm_num) hM
  refine ⟨fun x hx hv => ball_stays hx (hU x hx hv).2.1,?_,?_,?_⟩
  · intro x hx hv
    obtain ⟨_,_,hs,hw,ha,_⟩ := hU x hx hv
    exact end_cost (hf x hx) hv ha (hM.trans hs) hβ.1 hw
  · intro x hx y hy h
    obtain ⟨_,_,hs,_,ha,hd⟩ := hU x hx h.1
    obtain ⟨_,_,ht,_,hb,_⟩ := hU y hy h.2.1
    obtain ⟨a,h₁,h₂⟩ := end_value (hf x hx) h.1 ha
    obtain ⟨b,h₃,h₄⟩ := end_value (hf y hy) h.2.1 hb
    obtain ⟨c,hc,hc'⟩ := fee_derivative (U := U) (v := fun z => ‖f z‖) hβ he hm
      h.1 h.2.1 hs ht h₁ h₃ h₂ h₄ (hd _ hy h.2.1)
    refine ⟨c,hc,hc'.trans ?_⟩
    rw [neg_mul,neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpay (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (norm_nonneg _))
  intro x hx y hy h
  have ho (s : E) (hs : s ∈ closedBall (0:E) r)
      (t : E) (ht : t ∈ closedBall (0:E) r) :=
    (hh s hs).2.2.2 t ht
  exact edge_derivative (convex_closedBall _ _) (zero_le_one.trans hk) zero_le_one
    (fun s hs => (hh s hs).1)
    (fun s hs t ht => ⟨(abs_norm_sub_norm_le _ _).trans (ho s hs t ht).1,(ho s hs t ht).2⟩)
    (fun s hs => (hh s hs).2.2.1) hx hy h (hU x hx h.1).1 (hU y hy h.2.1).1

end UniqueCFT.Rigidity.Chain.Tariff
end
