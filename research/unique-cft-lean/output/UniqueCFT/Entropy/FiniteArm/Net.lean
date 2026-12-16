module

public import UniqueCFT.Entropy.FiniteArm.Law
public import UniqueCFT.Entropy.WordLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A fixed positive pulse step

Use the long periodic comparison at the given step. Each of the three
short cuts is charged to the drop between two finite secants. Only the
number of periods tends to infinity, leaving both secants in the bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.FiniteArm

open Set PulseWord PulseWord.Path

variable {d : Path → Path → ℝ} {I : Path → ℝ} {F : ℝ → ℝ}
    {h b A e t : ℝ}

/-- The three cuts and the absolute signed cap cost are controlled
simultaneously. -/
theorem short_cost (hd : MergeLaw d) (hs : Short d I F t e) :
    cost d (pulses period) + |I (pulses period)| ≤ 3 * shortCost F t + 4 * e := by
  have hc : cost d (pulses period) =
      cost d [.pulse true] + d [.pulse false] [.pulse true] +
        d [.pulse false] [.pulse false, .pulse true] +
        d [.pulse true] [.pulse false, .pulse false, .pulse true] := rfl
  rw [hd.cost_singleton] at hc
  linarith only [hc, hs.first, hs.second, hs.third, hs.cap]

/-- No equality between the two signed arms is needed for the lower
bound, only nonnegativity of each merge. -/
theorem net_rate_nonneg (hf : Fixed d I F h b) (hh : 0 < h) :
    0 ≤ F (4*h) / (4*h) + net d I (pulses period) / (4*h) + b :=
  (div_nonneg (add_nonneg (hf.merge.nonneg _ _) (hf.merge.nonneg _ _))
    (by positivity)).trans (hf.flat.pair_le hf.merge hf.replace hf.growth hh hf.cap 1 (by decide))

/-- The flat defect at the enlarged comparison length pays for the
entire period through a finite drop of slope. -/
theorem period_rate (hh : 0 < h) (hA : 4 ≤ A)
    (hup : net d I (pulses period) ≤ 3 * shortCost F (A * h) + 4 * e)
    (hF : AntitoneOn (fun x => F x / x) (Ioi 0)) :
    net d I (pulses period) / (4*h) ≤
      (3*A/2) * (F (4*h) / (4*h) - F (2*(A*h)) / (2*(A*h))) + e / h := by
  have ha : 0 < A := by linarith
  have hdrop : F (A*h) / (A*h) ≤ F (4*h) / (4*h) :=
    hF (show 0 < 4*h by positivity) (show 0 < A*h by positivity)
      (mul_le_mul_of_nonneg_right hA hh.le)
  calc
    _ ≤ (3 * shortCost F (A*h) + 4 * e) / (4*h) :=
      div_le_div_of_nonneg_right hup (by positivity)
    _ = (3*A/2) * (F (A*h) / (A*h) - F (2*(A*h)) / (2*(A*h))) + e / h := by
      unfold shortCost
      field_simp
      ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub hdrop le_rfl)
      (by positivity)) _

/-- A scaled finite secant at radius R and relative length v. -/
def secant (F : ℝ → ℝ) (R v : ℝ) : ℝ := F (v * R) / v

theorem secant_eq {R v : ℝ} (hR : 0 < R) :
    secant F R v = R * (F (v * R) / (v * R)) := by
  rw [secant, mul_comm v R, mul_div_assoc', mul_div_mul_left _ _ hR.ne']

theorem scaled_antitone {R : ℝ} (hR : 0 < R)
    (hF : AntitoneOn (fun x => F x / x) (Ioi 0)) : AntitoneOn (secant F R) (Ioi 0) := by
  intro u hu v hv huv
  rw [secant_eq hR, secant_eq hR]
  exact mul_le_mul_of_nonneg_left (hF (mul_pos hu hR) (mul_pos hv hR)
    (mul_le_mul_of_nonneg_right huv hR.le)) hR.le

/-- Net loss at physical scale 2R, with step 2lR and a fixed multiplier
A independent of the auxiliary cap parameter. -/
theorem finite_rate_of_net {R l i E : ℝ} (hR : 0 < R) (hl : 0 < l) (hA : 4 ≤ A)
    (hf : Fixed d I F (2*l*R) b)
    (hs : net d I (pulses period) ≤ 3 * shortCost F (A*(2*l*R)) + 4 * e)
    (hF : AntitoneOn (fun x => F x / x) (Ioi 0))
    (hcap : 2 * R * b ≤ -(2 * R * i) + E) :
    R * i ≤ secant F R (8*l) +
      (3*A/2) * (secant F R (8*l) - secant F R (4*A*l)) + e / (2*l) + E / 2 := by
  have hh := mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) hl) hR
  have he := (net_rate_nonneg hf hh).trans
    (add_le_add_left (add_le_add_right (period_rate hh hA hs hF) _) _)
  have hu := mul_le_mul_of_nonneg_left he hR.le
  rw [mul_zero, show 4 * (2*l*R) = 8*l*R by ring,
    show 2*(A*(2*l*R)) = 4*A*l*R by ring] at hu
  rw [secant_eq hR, secant_eq hR, show e / (2*l) = R * (e / (2*l*R)) by field_simp]
  linarith only [hu, hcap]

/-- The three pointwise short-cut bounds suffice for the net rate. -/
theorem finite_rate {R l i E : ℝ} (hR : 0 < R) (hl : 0 < l) (hA : 4 ≤ A)
    (hf : Fixed d I F (2*l*R) b) (hs : Short d I F (A*(2*l*R)) e)
    (hF : AntitoneOn (fun x => F x / x) (Ioi 0))
    (hcap : 2 * R * b ≤ -(2 * R * i) + E) :
    R * i ≤ secant F R (8*l) +
      (3*A/2) * (secant F R (8*l) - secant F R (4*A*l)) + e / (2*l) + E / 2 :=
  finite_rate_of_net hR hl hA hf ((le_abs_self _).trans (hs.period hf.merge)) hF hcap

end UniqueCFT.Entropy.FiniteArm
end
