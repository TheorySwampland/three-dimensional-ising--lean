module

public import NonGaussianQFT.Energy.SmoothBox
public import NonGaussianQFT.Energy.Form
import NonzeroQFT.SelectionGibbs

/-! A two-scale estimate for the inverse covariance. Move the intermediate
average from one profile to the other and estimate the remaining difference
at the smaller scale. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.HasEnergyBound

variable {ν : CriticalState} (h : HasEnergyBound ν)
include h

private theorem cross_lineAvg (i : Fin 3) (b : ℕ) (u v : Profile) :
    cross ν (lineAvg i b u) v = cross ν u (lineAvg i b v) := by
  have hs (z : Site) : cross ν (shift (-z) u) v = cross ν u (shift z v) := by
    rw [← cross_shift ν z (shift (-z) u) v, ← shift_add, add_neg_cancel, shift_zero]
  rw [← h.form_apply, ← h.form_apply]
  simp only [lineAvg, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_eq_mul]
  simp only [h.form_apply]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have he : (((2 * b + 1 - 1 - k : ℕ) : ℤ) - b) = -((k : ℤ) - b) := by omega
  rw [he, Pi.single_neg, hs]

/-- Symmetric averaging is self-adjoint for the inverse covariance form. -/
theorem cross_avg (b : ℕ) (u v : Profile) : cross ν (avg b u) v = cross ν u (avg b v) := by
  unfold avg
  rw [h.cross_lineAvg, h.cross_lineAvg, h.cross_lineAvg,
    lineAvg_comm 2 1, lineAvg_comm 2 0, lineAvg_comm 1 0]

/-- Split the cross energy at the intermediate scale `b`. The averaged term
uses the costs at `b,t`. The remainder uses those at `r,b` and gains a factor
of `(b/t)²` in the squared estimate. -/
theorem exists_cross_cost_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r b t : ℕ, 0 < r → r ≤ b → b ≤ t → ∀ u v : Profile,
      |cross ν u v| ^ 2 ≤ C * cost r u * cost t v *
        (1 / (boxSusceptibility ν b * boxSusceptibility ν t) +
          ((b : ℝ) / t)^2 / (boxSusceptibility ν r * boxSusceptibility ν b)) := by
  obtain ⟨K, hK, hupper⟩ := h.upper
  refine ⟨28 * K ^ 2, by positivity, ?_⟩
  intro r b t hr hrb hbt u v
  have hb := hr.trans_le hrb
  have ht := hb.trans_le hbt
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hχ : 0 ≤ boxSusceptibility ν b :=
    Finset.sum_nonneg fun x _ => ν.spinCorrelation_nonneg x
  have hsm : cost b (avg b u) ≤ 14 * cost r u := by
    have hu : dot u u ≤ cost r u :=
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (gradientSq_nonneg u))
    linarith only [cost_avg_le b u, hu, dot_nonneg u]
  have hrem : cost b (v - avg b v) ≤ 14 * ((b : ℝ) / t)^2 * cost t v := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht')).mp
    exact (cost_sub_avg_le b t v).trans_eq (by field_simp)
  have hu : energy ν (avg b u) ≤ K * (14 * cost r u) / boxSusceptibility ν b :=
    (hupper b hb _).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsm hK.le) hχ)
  have hv : energy ν (v - avg b v) ≤
      K * (14 * ((b : ℝ) / t)^2 * cost t v) / boxSusceptibility ν b :=
    (hupper b hb _).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrem hK.le) hχ)
  have h₁ : cross ν (avg b u) v ^ 2 ≤ 14 * K ^ 2 * cost r u * cost t v *
      (1 / (boxSusceptibility ν b * boxSusceptibility ν t)) := by
    refine (h.cross_sq_le _ _).trans ((mul_le_mul hu (hupper t ht v)
      (energy_nonneg _ _) ((energy_nonneg _ _).trans hu)).trans_eq ?_)
    rw [div_mul_div_comm]
    ring
  have h₂ : cross ν u (v - avg b v) ^ 2 ≤ 14 * K ^ 2 * cost r u * cost t v *
      (((b : ℝ) / t)^2 / (boxSusceptibility ν r * boxSusceptibility ν b)) := by
    refine (h.cross_sq_le _ _).trans ((mul_le_mul (hupper r hr u) hv
      (energy_nonneg _ _) ((energy_nonneg _ _).trans (hupper r hr u))).trans_eq ?_)
    rw [div_mul_div_comm]
    ring
  have he : cross ν u v = cross ν (avg b u) v + cross ν u (v - avg b v) := by
    rw [h.cross_avg, ← h.cross_add_right, add_sub_cancel]
  rw [sq_abs, he]
  calc
    _ ≤ 2 * (cross ν (avg b u) v ^ 2 + cross ν u (v - avg b v) ^ 2) := by
      nlinarith only [sq_nonneg (cross ν (avg b u) v - cross ν u (v - avg b v))]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (by ring)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.HasEnergyBound
end
