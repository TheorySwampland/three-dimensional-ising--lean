module

public import StressTensor.IsingIII.QuarterTurn.Spectral.Calculus

/-! Spectral representation of the finite modular frequency windows.
Their products with the exponential weight are bounded at each cutoff. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn.Spectral

open Filter MeasureTheory Hilbert6.Spectral
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (smooth)
open scoped Topology InnerProductSpace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : StandardSubspace H)

/-- Extend the identification of the real calculus to a complex-valued
multiplier by taking its real and imaginary parts. -/
theorem integral_lift (f : C(Axis, ℂ)) {g : ℝ → ℂ} (hg : Continuous g)
    (he : ∀ s : Axis, f s = g s.val) :
    (pvm S).integral (fun s => g s.val) = lift S f := by
  let r := fun x => (g x).re
  let b := fun x => (g x).im
  have hr : Continuous r := Complex.continuous_re.comp hg
  have hb : Continuous b := Complex.continuous_im.comp hg
  let R : C(Axis, ℂ) := ⟨fun s => (r s.val : ℂ),
    Complex.continuous_ofReal.comp (hr.comp continuous_subtypeVal)⟩
  let B : C(Axis, ℂ) := ⟨fun s => (b s.val : ℂ),
    Complex.continuous_ofReal.comp (hb.comp continuous_subtypeVal)⟩
  have hf : f = R + Complex.I • B := by
    ext s
    change f s = (g s.val).re + Complex.I * (g s.val).im
    rw [he, mul_comm Complex.I, Complex.re_add_im]
  have hp : (fun s : spectrum ℝ (transform S) => g s.val) =
      (fun s => (r s.val : ℂ)) + Complex.I • (fun s => (b s.val : ℂ)) := by
    funext s
    change g s.val = (g s.val).re + Complex.I * (g s.val).im
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hu : (fun s : spectrum ℝ (transform S) => (r s.val : ℂ)) ∈
      BddMeasurable (spectrum ℝ (transform S)) := (continuous_mem_FClass (transform_selfAdjoint S)
    ⟨fun s => r s.val, hr.comp continuous_subtypeVal⟩).1
  have hv : (fun s : spectrum ℝ (transform S) => (b s.val : ℂ)) ∈
      BddMeasurable (spectrum ℝ (transform S)) := (continuous_mem_FClass (transform_selfAdjoint S)
    ⟨fun s => b s.val, hb.comp continuous_subtypeVal⟩).1
  rw [hf, map_add, map_smul, lift_real S (f := R) hr.continuousOn (fun _ => rfl),
    lift_real S (f := B) hb.continuousOn (fun _ => rfl), hp,
    (pvm S).integral_add hu ((BddMeasurable _).smul_mem Complex.I hv),
    (pvm S).integral_smul Complex.I hv, ← integral_cfc (transform_selfAdjoint S) hr,
    ← integral_cfc (transform_selfAdjoint S) hb]

/-- The low-frequency window as a multiplier on the real spectrum. -/
def cutoff (n : ℕ) (s : spectrum ℝ (transform S)) : ℂ := middle n s.val

theorem cutoff_bounded (n : ℕ) : cutoff S n ∈ BddMeasurable (spectrum ℝ (transform S)) :=
  (continuous_mem_FClass (transform_selfAdjoint S)
    ⟨fun s => middle n s.val, (middle_continuous n).comp continuous_subtypeVal⟩).1

theorem integral_cutoff (n : ℕ) : (pvm S).integral (cutoff S n) = low S n :=
  integral_cfc (transform_selfAdjoint S) (middle_continuous n)

/-- Each entire window is a bounded spectral integral. -/
theorem smooth_integral (n : ℕ) (z : ℂ) (ξ : H) :
    smooth S n z ξ =
      (pvm S).integral (fun s => Logarithm.windowPower n z s.val) ξ := by
  rw [Logarithm.smooth_lift, integral_lift S (Logarithm.windowMap n z)
    (Logarithm.windowPower_continuous n z) (fun _ => rfl)]

theorem weight_mul_cutoff (α : ℝ) (n : ℕ) :
    weight S α * cutoff S n =
      fun s => Logarithm.windowPower n ((α : ℂ) * Complex.I) s.val := by
  funext s
  rw [Pi.mul_apply, weight, cutoff, Logarithm.windowPower_eq, Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_neg, mul_assoc, ← mul_assoc Complex.I,
    Complex.I_mul_I, neg_one_mul, mul_neg, neg_mul]

theorem product_bounded (α : ℝ) (n : ℕ) :
    weight S α * cutoff S n ∈ BddMeasurable (spectrum ℝ (transform S)) := by
  let f : C(spectrum ℝ (transform S), ℂ) :=
    ⟨fun s => Logarithm.windowPower n ((α : ℂ) * Complex.I) s.val,
      (Logarithm.windowPower_continuous _ _).comp continuous_subtypeVal⟩
  rw [weight_mul_cutoff]
  exact ⟨f.continuous.measurable, ‖f‖, fun s => f.norm_coe_le_norm s⟩

theorem smooth_imaginary (α : ℝ) (n : ℕ) (ξ : H) :
    smooth S n ((α : ℂ) * Complex.I) ξ = (pvm S).integral (weight S α * cutoff S n) ξ := by
  rw [smooth_integral, weight_mul_cutoff]

/-- The same projection-valued measure gives the full real-time group. -/
theorem motion_integral (t : ℝ) (ξ : H) :
    motion S t ξ = (pvm S).integral
      (fun s => Complex.exp ((t : ℂ) * (Complex.I * Logarithm.angular s.val))) ξ := by
  let f (s : spectrum ℝ (transform S)) :=
    Complex.exp ((t : ℂ) * (Complex.I * Logarithm.angular s.val))
  have hf : f ∈ BddMeasurable (spectrum ℝ (transform S)) := by
    refine ⟨?_, 1, fun s => (Logarithm.norm_phase t _).le⟩
    unfold f Logarithm.angular logRatio
    fun_prop
  have hp (n : ℕ) : f * cutoff S n =
      fun s => Logarithm.windowPower n t s.val :=
    funext fun s => (Logarithm.windowPower_eq n t s.val).symm
  refine tendsto_nhds_unique
    (((motion S t).continuous.tendsto ξ).comp (low_tendsto S ξ))
    ((((pvm S).integral f).continuous.tendsto ξ).comp (low_tendsto S ξ) |>.congr fun n => ?_)
  simp only [Function.comp_apply]
  rw [← Inclusion.smooth_real, smooth_integral, ← hp, (pvm S).integral_mul hf
    (cutoff_bounded S n), integral_cutoff, mul_apply_eq_comp]

end StressTensor.IsingIII.QuarterTurn.Spectral
end
