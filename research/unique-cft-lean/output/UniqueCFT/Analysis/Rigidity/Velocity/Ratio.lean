module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The rate of a shorter chord is at least that of a longer chord
up to small error. In a chart with positive limiting length ratio,
the rates are also close in the opposite order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Filter
open scoped Topology

variable {a b c d e ε η C k t : ℝ}

def comparable (ε η e d a b : ℝ) : Prop :=
  0 < e → e ≤ d → b ≤ a + ε ∧ (a-b)*e ≤ ε*d ∧ (η*d ≤ e → a ≤ b + ε)

def scaleRatio (e d : ℝ) := min 1 (e/d)

theorem scaleRatio_mem (he : 0 ≤ e) (hd : 0 ≤ d) :
    scaleRatio e d ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg he hd),min_le_left _ _⟩

theorem scaleRatio_mul (he : 0 < e) (hl : e ≤ d) : scaleRatio e d * d = e := by
  have hd := he.trans_le hl
  rw [scaleRatio,min_eq_right ((div_le_one hd).mpr hl),div_mul_cancel₀ _ hd.ne']

theorem scaleRatio_pos (he : 0 < e) (hl : e ≤ d) : 0 < scaleRatio e d :=
  lt_min one_pos (div_pos he (he.trans_le hl))

def safeRatio (C ε η c t : ℝ) : Prop :=
  (c = 0 ∧ t < η ∧ C*|t-c| ≤ ε) ∨ C*|t-c| ≤ ε*|t|

theorem near_ratio (hε : 0 < ε) (hη : 0 < η) (c C : ℝ) :
    ∀ᶠ t in 𝓝 c, safeRatio C ε η c t := by
  have h : Continuous (fun t : ℝ => C*|t-c|) :=
    continuous_const.mul (continuous_id'.sub continuous_const).abs
  by_cases hc : c = 0
  · filter_upwards [eventually_lt_nhds (hc.trans_lt hη),
      (h.tendsto c).eventually_le_const (by simpa using hε)] with t ht hu
    exact Or.inl ⟨hc,ht,hu⟩
  have hu : Continuous (fun t : ℝ => ε*|t|) := continuous_const.mul continuous_id'.abs
  have hv : C*|c-c| < ε*|c| := by simpa using mul_pos hε (abs_pos.mpr hc)
  filter_upwards [h.continuousAt.eventually_lt hu.continuousAt hv] with t ht
  exact Or.inr ht.le

theorem compare_ratio (hε : 0 < ε) (he : 0 < e) (hl : e ≤ d)
    (hk : k ∈ Icc (1:ℝ) C) (hr : t*d = e) (ht : 0 < t)
    (hs : safeRatio C ε η c t) (hf : (a-b)*t = k*(t-c)) :
    b ≤ a + ε ∧ (a-b)*e ≤ ε*d ∧ (η*d ≤ e → a ≤ b + ε) := by
  have hd := he.trans_le hl
  have hu : |(a-b)*t| ≤ C*|t-c| := by
    rw [hf,abs_mul,abs_of_nonneg (zero_le_one.trans hk.1)]
    exact mul_le_mul_of_nonneg_right hk.2 (abs_nonneg _)
  rcases hs with ⟨hc,ht',hu'⟩|hs
  · have hek : a-b = k := mul_right_cancel₀ ht.ne' (by simpa [hc] using hf)
    refine ⟨by linarith only [hek,hk.1,hε],?_,?_⟩
    · rw [← hr,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hu.trans hu')) hd.le
    intro h
    exact False.elim ((mul_lt_mul_of_pos_right ht' hd).not_ge (hr.trans_ge h))
  rw [abs_of_pos ht] at hs
  have ha := abs_le.mp (hu.trans hs)
  have hb : -ε ≤ a-b := (mul_le_mul_iff_left₀ ht).mp (by rw [neg_mul]; exact ha.1)
  have ha' : a-b ≤ ε := (mul_le_mul_iff_left₀ ht).mp ha.2
  exact ⟨by linarith only [hb],(mul_le_mul_of_nonneg_right ha' he.le).trans
    (mul_le_mul_of_nonneg_left hl hε.le),fun _ => by linarith only [ha']⟩

end UniqueCFT.Rigidity.Velocity
end
