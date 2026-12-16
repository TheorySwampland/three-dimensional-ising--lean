module

public import UniqueCFT.Selection.Loop.PhysicalBound
public import UniqueCFT.Selection.PotentialRange
public import UniqueCFT.Selection.PotentialProbe

/-! Endpoint coordinates are the outer and inner disk labels. At a
fixed central mesh the active cap radius is half their difference.
Extend that formula outside the admissible part of the test space by
clamping to the interval of legal ratios. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open MeasureTheory Filter Set Real UniqueCFT.Geometry

variable {Ω : Type*}

def innerRadius (t : ℝ) (z : Sample Ω) := exp ((logRadii z.1).2 - t)

def capRadius (t : ℝ) (z : Sample Ω) :=
  let R := innerRadius t z
  let x := exp ((logRadii z.1).1 - t)
  max (R / 2) (min (2*R) ((x-R)/2))

theorem inner_pos (t : ℝ) (z : Sample Ω) : 0 < innerRadius t z := exp_pos _

theorem cap_pos (t : ℝ) (z : Sample Ω) : 0 < capRadius t z :=
  (half_pos (inner_pos t z)).trans_le (le_max_left _ _)

theorem cap_small (t : ℝ) (z : Sample Ω) : capRadius t z ≤ 2 * innerRadius t z :=
  max_le (by linarith [inner_pos t z]) (min_le_left _ _)

theorem cap_large (t : ℝ) (z : Sample Ω) : innerRadius t z ≤ 2 * capRadius t z := by
  have h : innerRadius t z / 2 ≤ capRadius t z := le_max_left _ _
  linarith only [h]

theorem cap_eq {t : ℝ} {z : Sample Ω}
    (h : LoopRange ((logRadii z.1).1 - t, (logRadii z.1).2 - t)) :
    capRadius t z = (exp ((logRadii z.1).1 - t) - innerRadius t z) / 2 := by
  let R := innerRadius t z
  let r := (exp ((logRadii z.1).1 - t) - R) / 2
  have hp : 0 < r := lt_trans (by norm_num) h.2.2.1.1
  have hu : R / r ∈ Ioo (1/2 : ℝ) 2 := h.2.2.2
  have hl := (lt_div_iff₀ hp).mp hu.1
  have hv := (div_lt_iff₀ hp).mp hu.2
  change max (R/2) (min (2*R) r) = r
  rw [min_eq_right (by linarith only [hl]), max_eq_right (by linarith only [hv])]

theorem scaled_inner (t : ℝ) (z : Sample Ω) :
    exp t * innerRadius t z = exp (logRadii z.1).2 := by
  rw [innerRadius, ← exp_add, add_sub_cancel]

theorem scaled_outer {t : ℝ} {z : Sample Ω}
    (h : LoopRange ((logRadii z.1).1 - t, (logRadii z.1).2 - t)) :
    exp t * (innerRadius t z + 2 * capRadius t z) = exp (logRadii z.1).1 := by
  rw [cap_eq h, mul_div_cancel₀ _ two_ne_zero, add_sub_cancel, ← exp_add, add_sub_cancel]

variable [MeasurableSpace Ω] {P : AngularProfile} (Q : AngularProbe P Ω)

theorem radii (t : ℕ → ℝ) (ij : ℕ × ℕ) :
    Observed (Q.law t ij) (innerRadius (t ij.2)) ∧ Observed (Q.law t ij) (capRadius (t ij.2)) := by
  obtain ⟨hn, hx, hy, _⟩ := Q.physical.mesh Q.angle (t ij.2) (P.scale ij.1)
  have hi : Observed (Q.law t ij) (innerRadius (t ij.2)) := by
    unfold innerRadius
    simpa only [law, logRadii, exp_sub, exp_add, div_eq_mul_inv] using
      (hn.mul hy).mul (Observed.const _ (exp (t ij.2))⁻¹)
  have ho : Observed (Q.law t ij) (fun z => exp ((logRadii z.1).1 - t ij.2)) := by
    simpa only [law, logRadii, exp_sub, exp_add, div_eq_mul_inv] using
      (hn.mul hx).mul (Observed.const _ (exp (t ij.2))⁻¹)
  refine ⟨hi, hi.half.measurable.sup ((hi.measurable.const_mul 2).inf
    (ho.sub hi).half.measurable), ?_⟩
  obtain ⟨C,hC⟩ := hi.bounded
  refine ⟨2*C, ?_⟩
  filter_upwards [hC] with z hz
  rw [abs_of_pos (cap_pos _ _)]
  exact (cap_small _ _).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hz) two_pos.le)

end UniqueCFT.Selection.AngularProbe
end
