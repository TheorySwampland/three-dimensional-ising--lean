module

public import StressTensor.Primary.Cocycle.Geometry

/-! In the normalized coordinates every magnetic and every stress
weight is a ratio of endpoint weights. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Cocycle

open QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Conservation

variable {b : Point 2} {k m : ℕ} {x : Config 2 k} {y : Config 2 m}

def offset (b : Point 2) (x : Config 2 k) : Config 2 k := fun i => x i - b

theorem offset_iff (h : IsSeparated (Fin.cons 0 x) y) (b : Point 2) :
    IsSeparated (Fin.cons 0 (offset b x)) (offset b y) ↔
      (∀ i, x i ≠ b) ∧ ∀ j, y j ≠ b := by
  have hs := (head_separated_iff.mp h).1
  have hi : Function.Injective (fun u : Point 2 => u - b) := fun _ _ he => sub_left_inj.mp he
  have he : IsSeparated (offset b x) (offset b y) := separated_map hs hi
  rw [head_separated_iff, and_iff_right he]
  simp only [offset, sub_ne_zero]

theorem jac_pos (Δ : ℝ) (h : IsSeparated (Fin.cons 0 x) y) : 0 < jac Δ x y := by
  obtain ⟨_, hx, hy⟩ := head_separated_iff.mp h
  exact mul_pos (Finset.prod_pos fun i _ => pow_pos (radius_pos_of_ne _ (hx i)) 6)
    (Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (radius_pos_of_ne _ (hy j)) _)

theorem jac_chart (Δ : ℝ) (hb : b ≠ 0) (h : IsSeparated (Fin.cons 0 x) y)
    (h' : IsSeparated (Fin.cons 0 (offset b x)) (offset b y)) :
    jac Δ (chart b ∘ x) (chart b ∘ y) =
      (radius b ^ 6) ^ k * (radius b ^ (2 * Δ)) ^ m *
      (jac Δ (offset b x) (offset b y) / jac Δ x y) := by
  obtain ⟨_, hx, hy⟩ := head_separated_iff.mp h
  obtain ⟨hx', hy'⟩ := (offset_iff h b).mp h'
  have hs (i : Fin k) :
      radius (chart b (x i)) ^ 6 = radius b ^ 6 * radius (x i - b) ^ 6 / radius (x i) ^ 6 := by
    rw [chart_radius hb (hx i) (hx' i), div_pow, mul_pow]
  have hm (i : Fin m) :
      radius (chart b (y i)) ^ (2 * Δ) =
        radius b ^ (2 * Δ) * radius (y i - b) ^ (2 * Δ) / radius (y i) ^ (2 * Δ) := by
    have hp := (radius_pos_of_ne _ hb).le
    have hn := (radius_pos_of_ne _ (hy i)).le
    have hd := (radius_pos_of_ne _ (sub_ne_zero.mpr (hy' i))).le
    rw [chart_radius hb (hy i) (hy' i), Real.div_rpow (mul_nonneg hp hd) hn,
      Real.mul_rpow hp hd]
  simp only [jac, offset, Function.comp_apply, hs, hm, Finset.prod_div_distrib,
    Finset.prod_mul_distrib, Fin.prod_const]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem scale_constant (Δ : ℝ) (k m : ℕ) (hb : b ≠ 0) :
    radius b ^ 6 * ((radius b ^ 6) ^ k * (radius b ^ (2 * Δ)) ^ m) *
      factor Δ (k+1) m (sqLength b) = 1 := by
  have hr := sqLength_pos hb
  have hs : radius b ^ 6 = sqLength b ^ 3 := by
    rw [← radius_sq, ← pow_mul]
  have hm : radius b ^ (2 * Δ) = sqLength b ^ Δ := by
    rw [← radius_sq]
    simpa using Real.rpow_natCast_mul (radius_pos_of_ne _ hb).le 2 Δ
  rw [hs, hm, factor_succ Δ k m hr, factor, Real.rpow_neg hr.le, Real.rpow_add hr,
    Real.rpow_mul_natCast hr.le, mul_comm (m : ℝ) Δ, Real.rpow_mul_natCast hr.le]
  norm_num
  have hn := (Real.rpow_pos_of_pos hr Δ).ne'
  field_simp

theorem weight_chart (Δ : ℝ) (hb : b ≠ 0) (h : IsSeparated (Fin.cons 0 x) y)
    (h' : IsSeparated (Fin.cons 0 (offset b x)) (offset b y)) :
    radius b ^ 6 * jac Δ (chart b ∘ x) (chart b ∘ y) * factor Δ (k+1) m (sqLength b) =
      jac Δ (offset b x) (offset b y) / jac Δ x y := by
  rw [jac_chart Δ hb h h', ← mul_assoc, mul_right_comm, scale_constant Δ k m hb, one_mul]

end StressTensor.Primary.Cocycle
end
