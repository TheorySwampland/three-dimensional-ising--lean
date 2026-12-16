module

public import UniqueCFT.Analysis.Quadrature.Curve
public import UniqueCFT.Analysis.Quadrature.Unfold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! High-order quadrature on an unbounded lattice with compact
support. The error only uses the three pure coordinate derivatives
of the requested order, with an absolute constant independent of
that order and of the target Banach space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {H p : ℕ} {A M : ℝ}

theorem pack_diff (hH : 0 < H) (hp : 1 ≤ p) (hs : ∀ x, A < ‖x‖ → f x = 0)
    (hc : ∀ x i, ContDiff ℝ p (curve f x i))
    (hd : ∀ x i, ‖iteratedDeriv p (curve f x i) 0‖ ≤ M) (y : Point) :
    ‖pack H f 0 - pack H f y‖ ≤ 3 * ((H:ℝ)⁻¹^p * (((active H A).card:ℝ)*M)) := by
  let e := fun i : Fin 3 => y i • (Pi.single i 1 : Point)
  have h (x : Point) (i : Fin 3) :
      ‖pack H f x - pack H f (x + e i)‖ ≤
        (H:ℝ)⁻¹^p * (((active H A).card:ℝ)*M) := by
    simpa only [curve,zero_smul,add_zero] using! curve_diff hH hp hs hc hd x i 0 (y i)
  have he : e 0 + e 1 + e 2 = y := by
    funext j
    fin_cases j <;> simp [e]
  have h₁ := h 0 0
  rw [zero_add] at h₁
  have h₂ := h (e 0) 1
  have h₃ := h (e 0+e 1) 2
  rw [he] at h₃
  exact (norm_sub_le_norm_sub_add_norm_sub _ (pack H f (e 0)) _).trans
    ((add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ (pack H f (e 0+e 1)) _).trans
      (add_le_add h₂ h₃))).trans_eq (by ring))

variable [CompleteSpace E]

theorem far (hH : 0 < H) (hp : 1 ≤ p) (hA : 1 ≤ A) (hf : Continuous f)
    (hs : ∀ x, A < ‖x‖ → f x = 0)
    (hc : ∀ x : Point, ∀ i : Fin 3,
      ContDiff ℝ p (fun t : ℝ => f (x + t • Pi.single i (1:ℝ))))
    (hd : ∀ x : Point, ∀ i : Fin 3,
      ‖iteratedDeriv p (fun t : ℝ => f (x + t • Pi.single i (1:ℝ))) 0‖ ≤ M) :
    ‖((H:ℝ)^3)⁻¹ • (∑' z : Index, f (fun i => (z i:ℝ)/H)) - ∫ x, f x‖ ≤
      2187 * A^3 * ((H:ℝ)⁻¹)^p * M := by
  have hM := (norm_nonneg _).trans (hd 0 0)
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have hc' : ∀ x i, ContDiff ℝ p (curve f x i) := hc
  have hd' : ∀ x i, ‖iteratedDeriv p (curve f x i) 0‖ ≤ M := hd
  have hdif := pack_diff hH hp hs hc' hd'
  have hv : volume.real cell = 1 := by rw [measureReal_def,volume_cell,ENNReal.toReal_one]
  have ht := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (s := cell)
    (f := fun y => pack H f 0 - pack H f ((H:ℝ)⁻¹ • y))
    (by rw [volume_cell]; exact ENNReal.one_lt_top)
    (fun y _ => hdif _)
  rw [integral_sub (integrableOn_const
      (by rw [volume_cell]; exact ENNReal.one_ne_top)) (pack_integrableOn hH hf hs),
    setIntegral_const,hv,one_smul,pack_integral hH hf hs,mul_one] at ht
  have hsum : (∑' z : Index, f (fun i => (z i:ℝ)/H)) = pack H f 0 := by
    refine tsum_congr fun z => congrArg f ?_
    funext i
    simp [offset,div_eq_inv_mul]
  rw [hsum,← inv_smul_smul₀ (by positivity : (H:ℝ)^3 ≠ 0) (∫ x, f x),← smul_sub,
    norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  have hc₁ := mul_le_mul_of_nonneg_right (active_card hH hA) hM
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc₁ (by positivity : 0 ≤ (H:ℝ)⁻¹^p))
    (by norm_num : (0:ℝ) ≤ 3)) (by positivity : 0 ≤ ((H:ℝ)^3)⁻¹)).trans_eq ?_
  field_simp
  ring

end UniqueCFT.Rigidity.Quadrature
end
