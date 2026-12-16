module

public import UniqueCFT.Observation.Layer

/-! The dyadic layer sum. Geometric growth controls the widths, whereas
the two-box gain supplies a convergent decreasing geometric series. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

theorem layerRadius_one_le (i : ℕ) : 1 ≤ layerRadius i :=
  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

/-- The core width and all the outer widths sum exactly to the last radius. -/
theorem sum_layerRadius (k : ℕ) :
    1 + ∑ i : Fin k, layerRadius i.val = layerRadius k := by
  rw [Fin.sum_univ_eq_sum_range layerRadius]
  unfold layerRadius
  have h := geom_sum_mul (2 : ℝ) k
  linarith only [h]

theorem layer_count_le (k : ℕ) :
    (k : ℝ) + 1 ≤ layerCountFactor * (1 + Real.log (layerRadius k)) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 ≤ (k : ℝ) := by positivity
  unfold layerCountFactor layerRadius
  rw [Real.log_pow, add_mul, one_mul, mul_add (Real.log 2)⁻¹,
    mul_comm (k : ℝ) (Real.log 2), inv_mul_cancel_left₀ h2.ne']
  linarith only [mul_nonneg hk h2.le, (inv_pos.mpr h2).le]

/-- The number of layers can be unbounded. The constant depends only on q. -/
theorem radial_sum_le {q : ℝ} (hq : 1 < q) (k : ℕ) :
    (∑ i : Fin k, layerRadius i.val ^ (1 - q)) ≤ radialMass q := by
  let a := (2 : ℝ) ^ (1 - q)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hb : a < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hq)
  have he (i : ℕ) : layerRadius i ^ (1 - q) = a ^ i := by
    unfold layerRadius a
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => a ^ i)]
  change _ ≤ (1 - a)⁻¹
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hb), mul_comm, mul_neg_geom_sum]
  exact sub_le_self _ (pow_nonneg ha.le _)

namespace Scale

variable {s : Scale} {T : Table} {B ε F : ℝ}

/-- The contribution of all cells of the finite table prior to bounding
the three different sums over outer layers. -/
theorem ControlledTable.sum_le (h : s.ControlledTable B ε F T) (hB : 0 ≤ B) :
    |T.core.total + ∑ i, (T.outer i).total| ≤
      2 * B ^ 2 * (((T.k : ℝ) + 1) * (s.N ^ 3 * s.screen) +
        s.L * (s.N ^ 3 * s.distortion) +
        (B * (1 + Real.log s.N) + radialMass s.q) * s.gain) := by
  have houter (i : Fin T.k) := outer_total_le hB (layerRadius_one_le i.val) (h.outer i)
  have hrad := radial_sum_le s.hq T.k
  have hd : 1 + ∑ i : Fin T.k, layerRadius i.val = s.L := (sum_layerRadius T.k).trans h.dyadic
  have he (d w : ℝ) : s.layerBound B d w =
      2 * B ^ 2 * (s.N ^ 3 * s.screen) + d * (2 * B ^ 2 * (s.N ^ 3 * s.distortion)) +
      w * (2 * B ^ 2 * s.gain) := by unfold layerBound; ring
  calc
    _ ≤ |T.core.total| + ∑ i, |(T.outer i).total| :=
      (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ s.layerBound B 1 (B * (1 + Real.log s.N)) +
        ∑ i : Fin T.k, s.layerBound B (layerRadius i.val) (layerRadius i.val ^ (1 - s.q)) :=
      add_le_add (core_total_le hB h.core) (Finset.sum_le_sum fun i _ => houter i)
    _ = 2 * B ^ 2 * (((T.k : ℝ) + 1) * (s.N ^ 3 * s.screen) +
        s.L * (s.N ^ 3 * s.distortion) +
        (B * (1 + Real.log s.N) +
          ∑ i : Fin T.k, layerRadius i.val ^ (1 - s.q)) * s.gain) := by
      simp_rw [he]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, ← Finset.sum_mul, ← hd]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right
        (add_le_add_right hrad _) s.gain_pos.le) _) (by positivity)

end Scale
end UniqueCFT.Observation
end
