module

public import UniqueCFT.Selection.PotentialMixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual increase from a half opening to the full opening on
one wing. Only the isolated wedge change and the final equal-angle
work remain on the right-hand side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.WingMotion

open Entropy Entropy.Sweep Entropy.Sweep.Shoulder MeasureTheory Set Real

variable {S : Finset Site → ℝ} {M s u β γ η : ℝ}

def discrepancy (S : Finset Site → ℝ) (s β : ℝ) :=
  s ^ 2 * ∫ φ in (0 : ℝ)..(β / 4), sin φ * (isolated S s (β/2) φ - isolated S s β φ)

theorem isolated_order (h : StripEntropy S M) (hs : 0 < s) (hb : 0 < β)
    (hp : β < π) {φ : ℝ} (hφ : φ ∈ Icc 0 (β/4)) :
    isolated S s β φ ≤ isolated S s (β/2) φ := by
  have h₁ : φ ∈ Icc 0 (β/2) := ⟨hφ.1,by linarith only [hφ.2,hb]⟩
  have h₂ : φ ∈ Icc 0 β := ⟨hφ.1,by linarith only [hφ.2,hb]⟩
  simp only [isolated, point_rise hs.le ((half_lt_self hb).trans hp) h₁,
    point_rise hs.le hp h₂]
  exact sub_le_sub_left (TwoSided.pressure_antitone h.submod h.site
    (left_measurableSet _ _) (left_measurableSet _ _)
    (left_antitone s (half_pos hb) (half_lt_self hb).le hp) _) _

theorem discrepancy_nonneg (h : StripEntropy S M) (hs : 0 < s) (hb : 0 < β)
    (hp : β < π) : 0 ≤ discrepancy S s β := by
  apply mul_nonneg (sq_nonneg _)
  apply intervalIntegral.integral_nonneg (by linarith only [hb] : 0 ≤ β / 4)
  intro φ hφ
  exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith only [hφ.2,hb,hp]))
    (sub_nonneg.mpr (isolated_order h hs hb hp hφ))

def advance (h : StripEntropy S M) (g : Balance S η)
    (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 η) (hg : γ ∈ Ioc 0 η) (hle : γ ≤ β) :
    WingAdvance where
  final := tail h zero_lt_one hs u hb.1 (hb.2.trans_lt g.angle)
  before := read S s u (β/2) γ
  after := read S s u β γ
  disk := rootMean S s
  straight := isolated S s β
  before_sine := read_sine h s u (β/2) γ
  after_sine := read_sine h s u β γ
  isolated := ((integrable_isolated h.site s (β/2) 0 (β/4)).sub
    (integrable_isolated h.site s β 0 (β/4))).continuousOn_mul continuous_sin.continuousOn
  shrinks := fun _ hφ => read_shrinks h hs u γ hb.1 (hb.2.trans_lt g.angle) hφ
  includes := by
    intro φ _
    simp only [read,isolated,sub_sub_cancel,le_refl]
  old_ray := div_nonneg (integral_nonneg (fromLeft_nonneg h.submod h.site _ _ _ _))
    (sin_pos_of_pos_of_lt_pi (half_pos hb.1)
      ((half_lt_self hb.1).trans (hb.2.trans_lt g.angle))).le
  old_gap := fun φ _ => fromLeft_nonneg h.submod h.site s (β/2) u γ (rise s φ)
  new_ray := by
    simp only [tail,one_mul]
    exact read_ray_le h g hs hu hb hg hle
  new_gap := by
    intro φ _
    simp only [tail,one_mul]
    exact fromLeft_mono h.submod h.site s β hu hg.1 hle (hb.2.trans_lt g.angle) (rise s φ)

theorem force_step (h : StripEntropy S M) (g : Balance S η)
    (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 η) (hg : γ ∈ Ioc 0 η) (hle : γ ≤ β) :
    mixed S s β u γ - mixed S s (β/2) u γ ≤
      (8 * payment S s u β + discrepancy S s β) / s := by
  have ht := (advance h g hs hu hb hg hle).force_bound
  have he := tail_payment h zero_lt_one hs u hb.1 (hb.2.trans_lt g.angle)
  rw [one_mul,one_mul] at he
  rw [← read_force h g hs hu hb hg, ← read_force h g hs hu (half_mem hb) hg, ← he,
    ← mul_div_assoc]
  simpa only [WingAdvance.finalForce, WingAdvance.initialForce, WingAdvance.cost,
    WingAdvance.wedge, advance, tail, one_mul, discrepancy, isolated, read] using ht

end UniqueCFT.Selection.WingMotion
end
