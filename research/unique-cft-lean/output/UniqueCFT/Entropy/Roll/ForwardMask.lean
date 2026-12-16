module

public import UniqueCFT.Geometry.Roll.ForwardAxis
public import UniqueCFT.Entropy.Roll.ForwardInset
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An enlarged rear window with the same folded cut. Its filled
union with the front admits a common inward contraction, even when
the full circular rear itself could not be contracted that way. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Real Metric Filter Entropy.Sweep.Curve
open scoped Topology

def pivot : ℂ := -(1/4:ℝ)

def mask (η ρ : ℝ) : Set ℂ :=
  ball 0 16 ∩ {z | bent η z < -ρ}

def skirt (η ρ : ℝ) : Set ℂ := mask η ρ \ closedBall 0 1

variable {η ρ s r d κ k h : ℝ} {z w : ℂ} {A B : Set ℂ} {c : ℝ → ℂ}

theorem pivot_norm : ‖pivot‖ = 1/4 := by
  rw [pivot,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]

theorem bent_continuous (η : ℝ) : Continuous (bent η) := by
  unfold bent
  fun_prop

theorem mask_open (η ρ : ℝ) : IsOpen (mask η ρ) :=
  isOpen_ball.inter (isOpen_lt (bent_continuous η) continuous_const)

theorem skirt_open (η ρ : ℝ) : IsOpen (skirt η ρ) :=
  (mask_open η ρ).sdiff isClosed_closedBall

theorem contract_pivot (hs : s ∈ Ioo 0 1) (hw : dist pivot w < r)
    (hz : dist z w ≤ r) : dist (s • z - (s-1) • pivot) w < r := by
  have he : s • z - (s-1) • pivot - w = s • (z-w)+(1-s) • (pivot-w) := by
    rw [sub_smul,one_smul,sub_smul,one_smul,smul_sub,smul_sub]
    abel
  rw [dist_eq_norm,he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs.1,
    abs_of_pos (sub_pos.mpr hs.2),← dist_eq_norm,← dist_eq_norm]
  linarith only [mul_le_mul_of_nonneg_left hz hs.1.le,mul_lt_mul_of_pos_left hw (sub_pos.mpr hs.2)]

theorem mask_inset (hη : |η| ≤ 1/8) (hρ : ρ ≤ 1/32) : Inset (mask η ρ) pivot := by
  have he : closure (mask η ρ) ⊆ {z | bent η z ≤ -ρ} :=
    closure_minimal (fun z hz => (show bent η z < -ρ from hz.2).le) (isClosed_le (bent_continuous η) continuous_const)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with s hs z hz
  refine ⟨contract_pivot hs (by rw [dist_zero_right,pivot_norm]; norm_num)
    (closure_ball_subset_closedBall (closure_mono inter_subset_left hz)),?_⟩
  change bent η _ < -ρ
  have hb : bent η (s • z - (s-1) • pivot) =
      s * bent η z - (1-s)*√(1-η^2)/4 := by
    simp only [bent,pivot,Complex.sub_re,Complex.sub_im,Complex.smul_re,
      Complex.smul_im,smul_eq_mul,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,mul_zero,sub_zero,
      abs_mul,abs_of_pos hs.1]
    ring
  rw [hb]
  have hm : bent η z ≤ -ρ := he hz
  have hl : ρ < √(1-η^2)/4 := by linarith only [hρ,(bent_norm hη).2.1]
  linarith only [mul_le_mul_of_nonneg_left hm hs.1.le,
    mul_lt_mul_of_pos_left hl (sub_pos.mpr hs.2)]

theorem inset_union (ha : Inset A pivot) (hb : Inset B pivot) : Inset (A ∪ B) pivot := by
  filter_upwards [ha,hb] with s hs ht z hz
  rw [closure_union] at hz
  exact hz.imp (hs z) (ht z)

theorem pivot_disk : Inset (ball 0 1) pivot := by
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with s hs z hz
  exact contract_pivot hs (by rw [dist_zero_right,pivot_norm]; norm_num)
    (closure_ball_subset_closedBall hz)

theorem drift_pivot (hc : Continuous c) (hh : h ≤ 1/4) (hk : -1 ≤ k)
    (hb : ∀ t ∈ Icc 0 h, ‖c t‖ ≤ t) : Inset (drift c k h) pivot := by
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with s hs z hz
  obtain ⟨t,ht,he⟩ := drift_witness hc hz
  refine ⟨t,ht,contract_pivot hs ?_ he⟩
  rw [dist_eq_norm]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [pivot_norm]
  linarith only [hb t ht,ht.2,hh,mul_le_mul_of_nonneg_right hk ht.1]

theorem linear_pivot (hκ : κ ≤ 1) (hh : h ≤ 1/4) : Inset (linearSweep κ h) pivot := by
  rw [drift_linear]
  refine drift_pivot Complex.continuous_ofReal hh (neg_le_neg hκ) ?_
  intro t ht
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]

theorem front_pivot (hd : 0 < d) (hk : 0 ≤ k) (hh : h ≤ 1/4) :
    Inset (frontSweep d k h) pivot :=
  drift_pivot ((continuous_center d).comp (show Continuous (fun t => -(t/d)) by fun_prop))
    hh (by linarith only [hk]) (fun _ ht => center_le_arc hd ht.1)

end UniqueCFT.Geometry.Roll
end
