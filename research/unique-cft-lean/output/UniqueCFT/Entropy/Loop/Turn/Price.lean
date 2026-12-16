module

public import UniqueCFT.Entropy.Loop.Turn.Order
public import UniqueCFT.Entropy.Loop.TorqueTail
public import UniqueCFT.Entropy.Loop.Turn.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The tail starts at half the original radius. The centre gain and
the price of the tail have a common logarithmic envelope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Set Real MeasureTheory

def priceConstant (K D δ : ℝ) := 4 * (32*K + D * (1+log 64) / δ)

variable {R δ t u M K D X : ℝ} {S : Finset Site → ℝ}

theorem priceConstant_nonneg (hK : 0 ≤ K) (hD : 0 ≤ D) (hδ : 0 < δ) :
    0 ≤ priceConstant K D δ := by
  have hx : 0 ≤ log 64 := log_nonneg (by norm_num)
  unfold priceConstant
  positivity

theorem price_compare (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hδ : 0 < δ) (hR : 0 < R) (hu : 0 < u) (h : u ≤ R)
    (hn : 0 ≤ X) (hp : δ * (R/2 * X - 32*K*(1+log (2+R/2))) ≤ D*(1+log (2+64*R))) :
    (R+u)*X ≤ priceConstant K D δ * (1+log (2+R+u))^2 := by
  let m := 1+log (2+R+u)
  have hm : 0 ≤ log (2+R+u) := log_nonneg (by linarith only [hR,hu])
  have h₁ : 1+log (2+R/2) ≤ m :=
    add_le_add_right (log_le_log (by positivity) (by linarith only [hR,hu])) _
  have h₂ : 1+log (2+64*R) ≤ (1+log 64)*m := by
    have hx := log_le_log (by positivity : (0:ℝ) < 2+64*R)
      (by linarith only [hu] : 2+64*R ≤ 64*(2+R+u))
    rw [log_mul (by norm_num) (by positivity)] at hx
    unfold m
    linarith only [hx,mul_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 64)) hm]
  have h₃ : R/2*X - 32*K*(1+log (2+R/2)) ≤ D * (1+log 64) / δ * m := by
    conv_rhs => rw [div_mul_eq_mul_div]
    rw [le_div_iff₀ hδ]
    exact (mul_comm _ _).le.trans (hp.trans
      ((mul_le_mul_of_nonneg_left h₂ hD).trans_eq (mul_assoc _ _ _).symm))
  have h₄ : m ≤ m^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by unfold m; positivity) (le_add_of_nonneg_right hm)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ (priceConstant_nonneg hK hD hδ))
  unfold priceConstant
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hK),
    mul_le_mul_of_nonneg_right h hn]

theorem near_force (h : Range R δ) (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hb : Balance S (1/2)) (hh : Step.HalfBound S K) (hk : 0 ≤ K)
    (hu : 0 < u) (ht : t ∈ Icc 0 δ) :
    R/2 * force S R u (1/16) - 32*K*(1+log (2+R/2)) ≤
      R/2 * ∫ y in Ioc 0 (R/2), fromLeft S (radius R t) (incline t) u (incline t) y := by
  have ha := h.angle ht
  have hx := h.scale t ht
  have hd := incline_range (h.times ht)
  have ht' : incline t ∈ Ioc 0 (1/2:ℝ) := ⟨ha.2.2.1,by linarith only [hd.2]⟩
  have hF := force_order hs hb hu ha.1 hx.2 (by norm_num : (1/16:ℝ) ∈ Ioc 0 (1/2))
    ht' (by linarith only [hd.1])
  have hi := hb.integrable_left hs.submod hs.site ha.1 hu ht' ht'
  have h₀ := (half_pos h.positive).le
  have h₁ := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set (show Ioc 0 (R/2) ⊆ Ioi 0 from Ioc_subset_Ioi_self))
    (hi.mono_set (Ioi_subset_Ioi h₀))
  rw [Ioc_union_Ioi_eq_Ioi h₀] at h₁
  have h₂ := force_tail hs he hh hk ha.1 u hd (div_le_div_of_nonneg_right hx.2 two_pos.le)
  rw [le_div_iff₀ (by linarith only [h.positive] : 0 < 1+R/2)] at h₂
  have h₃ : 0 ≤ ∫ y in Ioi (R/2), fromLeft S (radius R t) (incline t) u (incline t) y :=
    integral_nonneg
    (fromLeft_nonneg hs.submod hs.site (radius R t) (incline t) u (incline t))
  change force S R u (1/16) ≤ mixed S (radius R t) (incline t) u (incline t) at hF
  rw [mixed,h₁] at hF
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hF h₀]

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
