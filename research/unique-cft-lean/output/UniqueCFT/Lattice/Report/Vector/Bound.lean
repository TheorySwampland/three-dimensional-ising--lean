module

public import UniqueCFT.Lattice.Report.Vector.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The price of the finite output table is a single power of the
outer radius weight. There is no volume factor from the number of
coarse assignments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D
open scoped Classical ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {j k : ℕ} {B : ℝ}

theorem height_bound {A : Type} (w : Weight) (a : A)
    {f : (Site → A) → ℝ} (hB : 0 ≤ B) (h : ∀ x, |f x| ≤ B) (hk : k ≤ 8*j)
    (y : Table A k) : |w.value^k * layer a f k y| ≤ (w.value^8)^j * (2*B) := by
  rw [abs_mul,abs_of_pos (pow_pos w.pos _),← pow_mul]
  refine mul_le_mul (pow_le_pow_right₀ w.lo.le hk) ?_ (abs_nonneg _) (pow_nonneg w.pos.le _)
  cases k with
  | zero => exact (h _).trans (by linarith only [hB])
  | succ k =>
    rw [layer,two_mul]
    exact (abs_sub _ _).trans (add_le_add (h _) (h _))

theorem vector_error (j : ℕ) (u v : Space P.menu.A) (k : ℕ) (y : Table P.menu.A k) :
    (D.vectorTrial j v - D.vectorTrial j u - D.vectorDerivative j u (v-u)) k y =
      w.value^k * layer a (fun x => D.trial (8*j) x v - D.trial (8*j) x u -
        fderiv ℝ (D.trial (8*j) x) u (v-u)) k y := by
  change D.vectorTrial j v k y - D.vectorTrial j u k y - D.vectorDerivative j u (v-u) k y = _
  rw [vectorTrial_apply,vectorTrial_apply,vectorDerivative_apply,scalarLayer,scalarLayer]
  cases k <;> simp only [layer] <;> ring

theorem vector_growth :
    ∃ B > (0:ℝ), ∀ (j : ℕ) u, u ∈ P.region w → ∀ v, v ∈ P.region w →
      ‖D.vectorTrial j v - D.vectorTrial j u - D.vectorDerivative j u (v-u)‖ ≤
        B * (j+2:ℝ)^6 * (w.value^8)^j * ‖v-u‖^2 := by
  obtain ⟨C,hC,h⟩ := D.growth
  have hw := w.pos
  refine ⟨2*C*8^6,by positivity,?_⟩
  intro j u hu v hv
  refine norm_le_points (by positivity) fun k y => ?_
  rcases le_or_gt k (8*j) with hk|hk
  · rw [D.vector_error]
    have ht := height_bound w a
      (f := fun x => D.trial (8*j) x v - D.trial (8*j) x u -
        fderiv ℝ (D.trial (8*j) x) u (v-u))
      (show 0 ≤ C * (↑(8*j)+(2:ℝ))^6 * (dist v u)^2 by positivity)
      (fun x => (h (8*j) x).error u hu v hv) hk y
    have hx : (↑(8*j)+(2:ℝ))^6 ≤ (8*((j:ℝ)+2))^6 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith
    rw [dist_eq_norm] at ht
    exact ht.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hC.le) (sq_nonneg ‖v-u‖))
      zero_le_two) (by positivity : 0 ≤ (w.value^8)^j)).trans_eq (by ring))
  change |D.vectorTrial j v k y - D.vectorTrial j u k y - D.vectorDerivative j u (v-u) k y| ≤ _
  rw [D.vectorTrial_off hk,D.vectorTrial_off hk,D.vectorDerivative_off hk,sub_zero,sub_zero,abs_zero]
  positivity

theorem vectorDerivative_gap (j : ℕ) (u : Space P.menu.A) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ‖fderiv ℝ (D.trial (8*(j+1)) x) u -
      fderiv ℝ (D.trial (8*j) x) u‖ ≤ r^j) :
    ‖D.vectorDerivative (j+1) u - D.vectorDerivative j u‖ ≤
      2*w.value^8*(w.value^8*r)^j := by
  have hw := w.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
    norm_le_points (by positivity) fun k y => ?_
  change |D.vectorDerivative (j+1) u v k y - D.vectorDerivative j u v k y| ≤ _
  rcases le_or_gt k (8*(j+1)) with hk|hk
  · let f := fun x => fderiv ℝ (D.trial (8*(j+1)) x) u v - fderiv ℝ (D.trial (8*j) x) u v
    have he (x) : |f x| ≤ r^j * ‖v‖ :=
      (Real.norm_eq_abs _).symm.le.trans (((fderiv ℝ (D.trial (8*(j+1)) x) u -
        fderiv ℝ (D.trial (8*j) x) u).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)))
    have h₁ := height_bound w a (by positivity : 0 ≤ r^j * ‖v‖) he hk y
    rw [vectorDerivative_apply,vectorDerivative_apply]
    refine le_trans (le_of_eq (congrArg abs ?_)) (h₁.trans_eq ?_)
    · cases k <;> simp only [layer,f] <;> ring
    · rw [pow_succ,mul_pow (w.value^8) r]
      ring
  rw [D.vectorDerivative_off hk,D.vectorDerivative_off (show 8*j < k by omega),sub_zero,abs_zero]
  positivity

end UniqueCFT.Report.Radial.Step
end
