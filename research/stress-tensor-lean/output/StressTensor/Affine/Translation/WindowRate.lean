module

public import StressTensor.Affine.Translation.Window
import Mathlib.Tactic.GCongr

/-! A single positive exponent absorbs the cubic volume loss of the
physical score, the fourth-moment truncation, and the boundary blocks. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter MeasureTheory QFTModel.Ising3D
open UniqueCFT.Report.Response (arm size)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

theorem window_rate {s M κ C P Q a : ℝ} (hs : 1 ≤ s) (hm : 0 ≤ M) (hM : M ≤ s^a)
    (ha : 0 < a) (hk : 12*a ≤ κ) (he : 12*a ≤ exponent)
    (hc : 0 ≤ C) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    windowCost s M (s^(6*a)) κ C P Q ≤ (C + C*P + C*Q) * s^(-a) := by
  have hs' := zero_lt_one.trans_le hs
  have hv : M^3 ≤ s^(3*a) := by
    refine (pow_le_pow_left₀ hm hM 3).trans_eq ?_
    rw [mul_comm, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_mul_natCast hs'.le]
  have hd : M^3 * s^(-6*a) ≤ s^(-a) := by
    refine (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ s^(-6*a))).trans ?_
    rw [← Real.rpow_add hs']
    exact Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  have hf : M^3 * s^(-exponent/2) ≤ s^(-a) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs
      (by linarith : -exponent/2 ≤ -6*a)) (by positivity)).trans hd
  have hu : s^(6*a) * s^(-κ) ≤ s^(-a) := by
    rw [← Real.rpow_add hs']
    exact Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  rw [windowCost, ← Real.rpow_neg hs'.le, ← neg_mul, add_mul, add_mul]
  apply add_le_add
  · apply add_le_add
    · exact (mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left hu hc)
    exact (le_of_eq (by ring : C*M^3*(s^(-6*a)*P) =
      C*P*(M^3*s^(-6*a)))).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  exact (le_of_eq (by ring : C*M^3*(Q*s^(-exponent/2)) =
    C*Q*(M^3*s^(-exponent/2)))).trans (mul_le_mul_of_nonneg_left hf (by positivity))

theorem window_power (ν : CriticalState) (m : ℕ) (hσ : Norm.TranslationBound ν 27) :
    ∃ η κ C : ℝ, 0 < η ∧ 0 < κ ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, s ≤ n → (n:ℝ)/s ≤ (s:ℝ)^η →
        ∀ (o : Site) (A : Finset (Label (box n) s o)) (e : Fin 3)
          (B : ℝ) (v : Fin m → Site → ℝ), 0 < B →
          (∀ i, ∀ x ∈ box n, |v i x| ≤ B) →
          (∀ i, ∀ x ∈ box n, ∀ y ∈ box n, |v i x - v i y| ≤ B * (latticeRadius (x-y):ℝ) / s) →
          |∫ σ, ∫ w, score ν (box n) (strength ν s) (translation s e) 0
            (report (box n) (strength ν s) (visible (box n) (label (box n) s o) A) σ w) *
            Ward.observed (box n) (strength ν s) v σ w ∂Ward.noise (box n) ∂ν.val.toMeasure| ≤
              C * (s:ℝ)^(-κ) * (B*(n:ℝ)^3*arm ν n)^m := by
  obtain ⟨η,κ,C,hη,hκ,hC,hc⟩ := box_power ν hσ
  obtain ⟨P,Q,hP,hQ,h⟩ := window_bound ν m
  let a := min κ exponent / 12
  have ha : 0 < a := div_pos (lt_min hκ exponent_pos) (by norm_num)
  have hk : 12*a ≤ κ := by unfold a; linarith [min_le_left κ exponent]
  have he : 12*a ≤ exponent := by unfold a; linarith [min_le_right κ exponent]
  refine ⟨min η a,a,(C + C*P + C*Q)*6^m,lt_min hη ha,ha,by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop 1] with s hs hs₁
  intro n hsn hn o A e B v hB hv hl
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs₁
  have hc' := hs n hsn
    (hn.trans (Real.rpow_le_rpow_of_exponent_le hs' (min_le_left η a))) o A e
  have hr := window_rate hs' (by positivity : 0 ≤ (n:ℝ)/s)
    (hn.trans (Real.rpow_le_rpow_of_exponent_le hs' (min_le_right η a)))
    ha hk he hC.le hP.le hQ.le
  rw [← sample_integral]
  have hu := h s n hs₁ hsn κ C _ e hc' B _ v hB (by positivity : 0 < (s:ℝ)^(6*a)) hv hl
  have hq := UniqueCFT.Report.Response.arm_pos ν n
  refine (hu.trans (mul_le_mul_of_nonneg_right hr (by positivity))).trans_eq ?_
  ring

theorem unweighted_power (ν : CriticalState) (hσ : Norm.TranslationBound ν 27) :
    ∃ η κ C : ℝ, 0 < η ∧ 0 < κ ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, s ≤ n → (n:ℝ)/s ≤ (s:ℝ)^η →
        ∀ (o : Site) (A : Finset (Label (box n) s o)) (e : Fin 3),
          size ν (meanScore ν (box n) (strength ν s) (translation s e) 0
            (visible (box n) (label (box n) s o) A)) ≤ C * (s:ℝ)^(-κ) := by
  obtain ⟨η,κ,C,hη,hκ,hC,h⟩ := box_power ν hσ
  refine ⟨η,κ,C,hη,hκ,hC,?_⟩
  filter_upwards [h] with s hs
  exact fun n hsn hn o A e => (hs n hsn hn o A e).size

end StressTensor.Affine.Translation
end
