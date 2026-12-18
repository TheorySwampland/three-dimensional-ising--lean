module

public import StressTensor.Local.Remote.Power

/-! Compare two finite magnetic Wick products by changing one slot
at a time. Each changed slot pays its own Hilbert norm, independently
of the dimensions of the common Gaussian spaces. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter MeasureTheory ProbabilityTheory
open StressTensor.Ward (polynomial polynomial_wick polynomial_slot powerCost three_power)
open scoped Topology ENNReal RealInnerProductSpace

variable {m : ℕ}

section Finite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem polynomial_diff_integrable (q r : Fin m → E) :
    Integrable (fun y => (polynomial q Finset.univ y - polynomial r Finset.univ y)^4)
      (stdGaussian E) := by
  have h := (polynomial_mem q (↑(4:ℕ)) (by simp)).sub
    (polynomial_mem r (↑(4:ℕ)) (by simp))
  simpa only [Real.norm_eq_abs, Pi.sub_apply, Even.pow_abs (by decide : Even 4)] using
    h.integrable_norm_pow'

def fourth (q r : Fin m → E) :=
  ∫ y, (polynomial q Finset.univ y - polynomial r Finset.univ y)^4 ∂stdGaussian E

omit [BorelSpace E] in
theorem fourth_nonneg (q r : Fin m → E) : 0 ≤ fourth q r :=
  integral_nonneg fun _ => Even.pow_nonneg (by decide : Even 4) _

theorem fourth_triangle (q t r : Fin m → E) :
    fourth q r ≤ 3^4 * (fourth q t + fourth t r) := by
  have h (y : E) : (polynomial q Finset.univ y - polynomial r Finset.univ y)^4 ≤
      3^4 * ((polynomial q Finset.univ y - polynomial t Finset.univ y)^4 +
        (polynomial t Finset.univ y - polynomial r Finset.univ y)^4) := by
    rw [← Even.pow_abs (by decide : Even 4)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le _ (polynomial t Finset.univ y) _) 4).trans ?_
    simpa only [add_zero, zero_pow (by decide : 4 ≠ 0), Even.pow_abs (by decide : Even 4)] using
      three_power (abs_nonneg (polynomial q Finset.univ y - polynomial t Finset.univ y))
        (abs_nonneg (polynomial t Finset.univ y - polynomial r Finset.univ y))
        (le_refl (0:ℝ)) 4
  have h₁ := polynomial_diff_integrable q t
  have h₂ := polynomial_diff_integrable t r
  refine (integral_mono (polynomial_diff_integrable q r)
    ((h₁.fun_add h₂).const_mul (3^4)) h).trans_eq ?_
  rw [integral_const_mul,integral_add h₁ h₂]
  rfl

theorem fourth_one {q r : Fin m → E} {k : Fin m} {B : ℝ}
    (ha : ∀ i, i ≠ k → q i = r i) (hb : ∀ i, ‖q i‖ ≤ B) :
    fourth q r ≤ powerCost m 4 * (∏ i : Fin m, if i = k then ‖q k-r k‖ else B)^4 := by
  let u i := if i = k then q k-r k else q i
  have hu (i : Fin m) (hi : i ≠ k) : u i = r i := by simp [u,hi,ha i hi]
  have he (y : E) : polynomial q Finset.univ y - polynomial r Finset.univ y =
      polynomial u Finset.univ y :=
    polynomial_slot (Finset.mem_univ k) ha hu (by simp [u]) y
  have hf (i : Fin m) : ‖u i‖ ≤ if i = k then ‖q k-r k‖ else B := by
    by_cases hi : i = k
    · simp [u,hi]
    simpa only [u,ite_eq_right hi] using hb i
  simpa only [fourth,he,Even.pow_abs (by decide : Even 4)] using
    polynomial_power u (d := 4) (by decide) hf

end Finite

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] [∀ n, FiniteDimensional ℝ (E n)]
    [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
    {q r : ∀ n, Fin m → E n} {B : ℝ}

theorem tendsto_one {k : Fin m} (ha : ∀ n i, i ≠ k → q n i = r n i)
    (hb : ∀ᶠ n in atTop, ∀ i, ‖q n i‖ ≤ B)
    (hd : Tendsto (fun n => ‖q n k-r n k‖) atTop (𝓝 0)) :
    Tendsto (fun n => fourth (q n) (r n)) atTop (𝓝 0) := by
  let g (x : ℝ) (i : Fin m) := if i = k then x else B
  have hc : Continuous (fun x : ℝ => ∏ i, g x i) := by
    apply continuous_finsetProd
    intro i _
    by_cases hi : i = k <;> simp [g,hi] <;> fun_prop
  have hz : (∏ i, g 0 i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (by simp [g])
  have hl := (((hc.tendsto 0).comp hd).pow 4).const_mul (powerCost m 4)
  rw [hz,zero_pow (by decide : 4 ≠ 0),mul_zero] at hl
  refine squeeze_zero' (.of_forall fun n => fourth_nonneg _ _) ?_ hl
  exact hb.mono fun n hn => fourth_one (ha n) hn

theorem tendsto_slots (J : Finset (Fin m)) (ha : ∀ n i, i ∉ J → q n i = r n i)
    (hq : ∀ᶠ n in atTop, ∀ i, ‖q n i‖ ≤ B) (hr : ∀ᶠ n in atTop, ∀ i, ‖r n i‖ ≤ B)
    (hd : ∀ i, Tendsto (fun n => ‖q n i-r n i‖) atTop (𝓝 0)) :
    Tendsto (fun n => fourth (q n) (r n)) atTop (𝓝 0) := by
  induction J using Finset.induction_on generalizing q with
  | empty =>
    have he : q = r := funext fun n => funext fun i => ha n i (by simp)
    simp [he,fourth]
  | @insert k J _ ih =>
    let t : ∀ n, Fin m → E n := fun n i => if i = k then r n i else q n i
    have ha' (n i) (hi : i ∉ J) : t n i = r n i := by
      by_cases he : i = k
      · simp [t,he]
      simp [t,he,ha n i (by simp [he,hi])]
    have ht : ∀ᶠ n in atTop, ∀ i, ‖t n i‖ ≤ B := by
      filter_upwards [hq,hr] with n hn hm i
      by_cases he : i = k <;> simp [t,he,hn,hm]
    have hd' (i) : Tendsto (fun n => ‖t n i-r n i‖) atTop (𝓝 0) := by
      by_cases he : i = k
      · simp [t,he]
      simpa only [t,ite_eq_right he] using hd i
    have h₁ := tendsto_one (q := q) (r := t) (k := k)
      (fun _ _ hi => by simp [t,hi]) hq (by simpa [t] using hd k)
    have h₂ := ih ha' ht hd'
    have hl := (h₁.add h₂).const_mul (3^4)
    rw [zero_add,mul_zero] at hl
    exact squeeze_zero (fun _ => fourth_nonneg _ _) (fun _ => fourth_triangle _ _ _) hl

theorem tendsto_polynomial_fourth (hq : ∀ᶠ n in atTop, ∀ i, ‖q n i‖ ≤ B)
    (hr : ∀ᶠ n in atTop, ∀ i, ‖r n i‖ ≤ B)
    (hd : ∀ i, Tendsto (fun n => ‖q n i-r n i‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y,
      (polynomial (q n) Finset.univ y - polynomial (r n) Finset.univ y)^4 ∂stdGaussian (E n))
      atTop (𝓝 0) :=
  tendsto_slots Finset.univ (by simp) hq hr hd

end StressTensor.Local.Remote
end
