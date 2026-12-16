module

public import UniqueCFT.Entropy.Repair.Contact
public import UniqueCFT.Entropy.Repair.Reverse
public import UniqueCFT.Geometry.ArcSine
public import UniqueCFT.Entropy.Inner.Unmasked
public import UniqueCFT.Entropy.Inner.Profile

/-! The angular reference, built on the unbounded two-shoulder window.
Splitting the actual horizontal force at tangency identifies both the
near circular contribution and the discarded ray exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Real Set MeasureTheory Filter Geometry

variable {S : Finset Site → ℝ} {M N s u β η : ℝ}

def ray (S : Finset Site → ℝ) (s u β : ℝ) : ℝ :=
  (∫ y in Ioi (rise s β), fromLeft S s β u β y) / sin β

def tail (h : StripEntropy S M) (hn : 0 < N) (hs : 0 < s) (u : ℝ)
    (hb : 0 < β) (hp : β < π) : ArcTail where
  N := N
  s := s
  β := β
  ray := ray S (N*s) (N*u) β
  gap φ := fromLeft S (N*s) β (N*u) β (rise (N*s) φ)
  N_pos := hn
  s_pos := hs
  β_pos := hb
  β_lt := hp
  ray_nonneg := div_nonneg (integral_nonneg fun _ => fromLeft_nonneg h.submod h.site _ _ _ _ _)
    (sin_pos_of_pos_of_lt_pi hb hp).le
  nonneg := fun _ _ => fromLeft_nonneg h.submod h.site _ _ _ _ _
  sine := (integrable_gap h.site _ _ _ _ _).continuousOn_mul continuous_sin.continuousOn
  weight := (integrable_gap h.site _ _ _ _ _).continuousOn_mul
    (continuous_const.sub continuous_cos).continuousOn

theorem tail_force (h : StripEntropy S M) (g : Balance S η)
    (hn : 0 < N) (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 η) :
    (tail h hn hs u hb.1 (hb.2.trans_lt g.angle)).force =
      N * force S (N*s) (N*u) β := by
  have ha := mul_pos hn hs
  have hi := g.integrable_left h.submod h.site ha (mul_pos hn hu) hb hb
  have hj := hi.mono_set (Ioi_subset_Ioi (rise_nonneg ha.le β))
  have he := intervalIntegral.integral_interval_add_Ioi hi hj
  have hp := sin_pos_of_pos_of_lt_pi hb.1 (hb.2.trans_lt g.angle)
  rw [integral_rise ha.le hb.1.le (hb.2.trans g.angle.le)] at he
  simp only [tail, ArcTail.force, ray, force, mixed]
  rw [← he, mul_assoc N (sin β), mul_div_cancel₀ _ hp.ne']
  ring

def wedge (h : StripEntropy S M) (hn : 0 < N) (hs : 0 < s) (u : ℝ)
    (hb : 0 < β) (hp : β < π) : SineWedge where
  toArcTail := tail h hn hs u hb hp
  e := isolated S (N*s) β
  slope := contactRate S (N*s)
  pair := stripGap S (2*(N*s))
  isolated := (integrable_isolated h.site _ _ _ _).continuousOn_mul continuous_sin.continuousOn

def upper (h : StripEntropy S M) (g : Balance S η) (he : ExteriorDecay S)
    (hn : 0 < N) (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 η)
    (h₁ : s ≤ 2*u) (h₂ : u ≤ 2*s) : UpperContact (force S) where
  side := tail h hn hs u hb.1 (hb.2.trans_lt g.angle)
  R := u
  small := h₁
  large := h₂
  e := isolated S (N*s) β
  isolated := (integrable_isolated h.site _ _ _ _).continuousOn_mul continuous_sin.continuousOn
  nonneg := fun _ hφ => isolated_nonneg h he (mul_pos hn hs) hb.1 (hb.2.trans_lt g.angle)
    ⟨hφ.1,hφ.2.trans (half_le_self hb.1.le)⟩
  force := (tail_force h g hn hs hu hb).trans
    (congrArg (N * ·) (g.symmetric (mul_pos hn hs) (mul_pos hn hu) hb))

theorem wedge_reference (h : StripEntropy S M) (hn : 0 < N) (hs : 0 < s) (u : ℝ)
    (hb : 0 < β) (hp : β < π) :
    (wedge h hn hs u hb hp).reference = N^2 * s *
      ∫ φ in (0 : ℝ)..β/2, sin φ * (rootMean S (N*s) -
        TwoSided.pressure S (joint (N*s) β (N*u) β) (-point (N*s) β (rise (N*s) φ))) := by
  simp only [wedge, tail, SineWedge.reference, isolated, fromLeft, sub_add_sub_cancel]

/-- The infinite straight-arm angular deficit recovered from the
folded slope profile. Endpoint values do not affect any integral. -/
def straight (S : Finset Site → ℝ) (r φ : ℝ) : ℝ :=
  Inner.fullProfile S r φ / (2 * r^2 * sin φ)

theorem straight_eq (S : Finset Site → ℝ) {r φ : ℝ} (hr : 0 < r) (hφ : φ ∈ Ioo 0 (π / 2)) :
    2 * r ^ 2 * (sin φ * straight S r φ) = Inner.fullProfile S r φ := by
  have hp := sin_pos_of_pos_of_lt_pi hφ.1 (hφ.2.trans_le (half_le_self pi_pos.le))
  rw [straight, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]

theorem integrable_straight (hm : SiteBound S M) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun φ => sin φ * straight S r φ) volume 0 (π/2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (half_pos pi_pos).le]
  have hi : IntegrableOn (Inner.fullProfile S r) (Ioo 0 (π/2)) := by
    simpa only [one_mul] using Inner.integrable_fullProfile hm Inner.unitMask r
  apply (hi.div_const (2*r^2)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
  rw [← straight_eq S hr hφ, mul_div_cancel_left₀ _ (by positivity)]

theorem total (h : StripEntropy S M) (hf : Inner.FlipInvariant S) {r : ℝ} (hr : 0 < r) :
    (∫ φ in (0 : ℝ)..(π/2), 2 * r ^ 2 * (sin φ * straight S r φ)) =
      r * contactRate S r := by
  rw [intervalIntegral.integral_of_le (half_pos pi_pos).le, integral_Ioc_eq_integral_Ioo,
    ← Inner.fullProfile_mass h hf hr]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hφ => straight_eq S hr hφ

/-- Actual two-sided reference with the chosen radius multiplier. -/
def reference (h : StripEntropy S M) (hf : Inner.FlipInvariant S) (hn : 0 < N)
    (hs : 0 < s) (u : ℝ) (hb : 0 < β) (hp : β < π) {D : ℝ} (hd : 0 ≤ D) :
    SineReference where
  toSineWedge := wedge h hn hs u hb hp
  factor := D
  factor_nonneg := hd
  δ := straight S (N*s)
  straight := integrable_straight h.site (mul_pos hn hs)
  total := total h hf (mul_pos hn hs)

end UniqueCFT.Entropy.Sweep.Shoulder
end
