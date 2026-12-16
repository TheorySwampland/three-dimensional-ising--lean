module

public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
public import UniqueCFT.Entropy.Pulse.RowFamily
import Mathlib.Tactic.Linarith

/-! Opening a fixed disk by two complete arms of any finite length.
The loss is controlled in the extended nonnegative reals before
the mean speed tends to the limiting speed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open UniqueCFT.Modular.Inclusion Geometry.Wedge Geometry.Pulse PulseWord.Algebra Sweep Filter
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {R z : ℝ}

def OpeningRate (G : Ground H) (R : ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ k : ℕ → ℝ,
    (∀ j, 0 < k j ∧ |k j| * R < 1) ∧ Tendsto k atTop (𝓝 R⁻¹) ∧
    Tendsto (fun j => info G.net G.vacuum R L (fun a => k j*a) (fun a => k j*a^2))
      atTop (𝓝 0) ∧ ∀ j i, Nonempty (CompactTests G.net (constantArm R L (k j) i))

theorem OpeningRate.of_families (v : Vacuum G.vacuum) (hJ : Reflection G.net G.vacuum)
    (hd : ArmLaw (netContact G.vacuum (planeNet G.net) R) z)
    (hz : armSlope (netContact G.vacuum (planeNet G.net) R) = z)
    {τ k e : ℕ → ℝ} (hR : 0 < R)
    (hk : ∀ n, 0 < k n ∧ R * |k n| < 1)
    (hm : Tendsto (fun n => mean (τ n) (k n)) atTop (𝓝 R⁻¹))
    (he : Tendsto e atTop (𝓝 0))
    (hf : ∀ n, Nonempty (Family G.net G.vacuum R (τ n) (k n) (-z + e n)))
    (ht : ∀ L : ℝ, 0 < L → ∀ w : ℝ, R * |w| < 1 → ∀ i,
      Nonempty (CompactTests G.net (constantArm R L w i))) :
    OpeningRate G R := by
  intro L hL
  have hspeed (n : ℕ) : 0 < mean (τ n) (k n) ∧ R * |mean (τ n) (k n)| < 1 := by
    have hf₀ := (hf n).some.lower
    have hf₁ := (hf n).some.upper
    have ha : 0 < 1 - 2 * τ n := by linarith
    have hb : 1 - 2 * τ n ≤ 1 := by linarith
    refine ⟨mul_pos ha (hk n).1,lt_of_le_of_lt ?_ (hk n).2⟩
    rw [mean,abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hb) hR.le
  have ha := fun n => ht L hL _ (hspeed n).2
  refine ⟨fun n => mean (τ n) (k n), fun n => ⟨(hspeed n).1,
    (mul_comm _ _).trans_lt (hspeed n).2⟩, hm, ?_, ha⟩
  have hu := ENNReal.tendsto_ofReal (he.mul_const (2*L))
  rw [zero_mul,ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => bot_le) ?_
  intro n
  obtain ⟨f⟩ := hf n
  obtain ⟨s,hs⟩ := f.schedule hL
  have hb := hs.terminal_bound v G.locality hJ f.lower.le (f.upper.le.trans (by norm_num))
    (fun i => (ha n i).some) hd hL
  rw [hz,← add_assoc,add_neg_cancel,zero_add] at hb
  exact hb

end UniqueCFT.Entropy.Pulse
end
