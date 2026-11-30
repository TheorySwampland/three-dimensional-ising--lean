module

public import NonzeroQFT.AngularCutoff
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Propagation of a cutoff error from the real edge into an angular strip.
The analytic multiplier below has the harmonic real part used in (A47). -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Set Complex
open scoped Topology

/-- Open angular rectangle with bottom edge on the real axis. -/
def angularRectangle (a T : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo (-a) a ∧ z.im ∈ Ioo 0 T}

private def barrier (freq T : ℝ) (z : ℂ) : ℂ :=
  I * Complex.sin (freq * (z - T * I)) / (Real.sinh (freq*T) : ℝ)

private theorem re_I_sin (u v : ℝ) :
    (I * Complex.sin ((u : ℂ) + v*I)).re = -(Real.cos u * Real.sinh v) := by
  rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp [Complex.mul_re, Complex.mul_im]
  rfl

private theorem barrier_re (freq T : ℝ) (z : ℂ) :
    (barrier freq T z).re =
      Real.cos (freq*z.re) * Real.sinh (freq*(T-z.im)) / Real.sinh (freq*T) := by
  have heq : (freq : ℂ) * (z - T * I) =
      ((freq*z.re : ℝ) : ℂ) + ((freq*(z.im-T) : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [barrier, Complex.div_ofReal_re, heq, re_I_sin,
    show freq * (T-z.im) = -(freq*(z.im-T)) by ring, Real.sinh_neg, mul_neg]

/-- The loss on the upper and side edges is bounded by the global norm bound M.
A smaller real-edge bound M exp(-A) propagates with an explicit harmonic exponent. -/
theorem norm_le_of_angular_rectangle {a T freq A M : ℝ}
    (hT : 0 < T) (hfreq : 0 < freq) (hangle : freq * a = Real.pi / 2)
    (hA : 0 ≤ A) {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (angularRectangle a T))
    (hedge : ∀ z ∈ frontier (angularRectangle a T), ‖F z‖ ≤ M)
    (hbottom : ∀ z ∈ frontier (angularRectangle a T), z.im = 0 → ‖F z‖ ≤ M * Real.exp (-A))
    {z : ℂ} (hz : z ∈ closure (angularRectangle a T)) :
    ‖F z‖ ≤ M * Real.exp (-(A * (Real.cos (freq*z.re) *
      Real.sinh (freq*(T-z.im)) / Real.sinh (freq*T)))) := by
  let U := angularRectangle a T
  let W (w : ℂ) := Complex.exp ((A : ℂ) * barrier freq T w)
  have hnorm (w : ℂ) : ‖W w‖ = Real.exp (A * (barrier freq T w).re) := by
    simp [W, Complex.norm_exp]
  have hopen : IsOpen U := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)
  let S := {w : ℂ | w.re ∈ Icc (-a) a ∧ w.im ∈ Icc 0 T}
  have hUS : U ⊆ S := fun _ h => ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
  have hclosed : IsClosed S := (isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_Icc.preimage Complex.continuous_im)
  have hcompact : IsCompact S :=
    (isCompact_Icc (α := ℝ) (a := -a) (b := a)).reProdIm (isCompact_Icc (a := 0) (b := T))
  have hd : Differentiable ℂ W := by dsimp [W, barrier]; fun_prop
  have hb := Real.sinh_pos_iff.mpr (mul_pos hfreq hT)
  have hprod : ‖W z * F z‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (hcompact.isBounded.subset hUS)
      (hd.diffContOnCl.smul hF) _ hz
    intro w hw
    have hws := (closure_minimal hUS hclosed) (frontier_subset_closure hw)
    have hout : w ∉ U := by simpa only [frontier, mem_sdiff, hopen.interior_eq] using hw.2
    change ‖W w * F w‖ ≤ M
    rw [norm_mul, hnorm]
    by_cases h0 : w.im = 0
    · have hb1 : (barrier freq T w).re ≤ 1 := by
        rw [barrier_re, h0, sub_zero, mul_div_cancel_right₀ _ hb.ne']
        exact Real.cos_le_one _
      calc
        _ ≤ Real.exp A * (M * Real.exp (-A)) := mul_le_mul
          (Real.exp_le_exp.mpr (mul_le_of_le_one_right hA hb1)) (hbottom w hw h0)
          (norm_nonneg _) (Real.exp_nonneg _)
        _ = M := by rw [Real.exp_neg]; field_simp
    · have hbd : w.re = -a ∨ w.re = a ∨ w.im = T := by
        by_contra h
        push Not at h
        exact hout ⟨⟨lt_of_le_of_ne hws.1.1 h.1.symm, lt_of_le_of_ne hws.1.2 h.2.1⟩,
          lt_of_le_of_ne hws.2.1 (Ne.symm h0), lt_of_le_of_ne hws.2.2 h.2.2⟩
      have hbar : (barrier freq T w).re = 0 := by
        rw [barrier_re]
        rcases hbd with h | h | h <;> simp [h, hangle, mul_neg]
      simpa only [hbar, mul_zero, Real.exp_zero, one_mul] using hedge w hw
  rw [norm_mul, hnorm, barrier_re] at hprod
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hprod

/-- At height b with top b+1, the bottom-edge harmonic exponent decays at
most exponentially in b. This is the lower bound in (A47). -/
theorem angular_harmonic_exponent_lower {freq b : ℝ} (hf : 0 < freq) (hb : 0 ≤ b) :
    (1 - Real.exp (-(2*freq))) * Real.exp (-(freq*b)) ≤
      Real.sinh freq / Real.sinh (freq*(b+1)) := by
  have hden := Real.sinh_pos_iff.mpr (mul_pos hf (by linarith : 0 < b+1))
  have hcoef : 0 ≤ 1 - Real.exp (-(2*freq)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hub : Real.sinh (freq*(b+1)) ≤ Real.exp (freq*(b+1))/2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-(freq*(b+1)))]
  apply (le_div_iff₀ hden).2
  calc
    _ ≤ (1 - Real.exp (-(2*freq))) * Real.exp (-(freq*b)) *
        (Real.exp (freq*(b+1))/2) :=
      mul_le_mul_of_nonneg_left hub (mul_nonneg hcoef (Real.exp_nonneg _))
    _ = Real.sinh freq := by
      rw [Real.sinh_eq]
      have h₁ : Real.exp (-(freq*b)) * Real.exp (freq*(b+1)) = Real.exp freq := by
        rw [← Real.exp_add]; congr 1; ring
      have h₂ : Real.exp (-(2*freq)) * Real.exp freq = Real.exp (-freq) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        _ = (Real.exp (-(freq*b))*Real.exp (freq*(b+1)) -
            Real.exp (-(2*freq))*(Real.exp (-(freq*b))*Real.exp (freq*(b+1))))/2 := by ring
        _ = _ := by rw [h₁, h₂]

/-- Bounds on the sides and bottom of the cutoff rectangles imply a linear
loss in their height when the dyadic cutoffs are removed. The factor D may
depend on b; in (A45) it is bounded by a constant times exp(3b). -/
theorem angular_cutoff_limit_at_height {a freq b D : ℝ} (ha : 0 < a) (hf : 0 < freq)
    (hangle : freq*a = Real.pi/2) (hb : 0 < b) (hD : 0 ≤ D)
    (u : ℕ → ℂ → ℂ) {L : ℂ}
    (hlim : Filter.Tendsto (fun j => u j (b * I)) Filter.atTop (𝓝 L))
    (hzero : ‖u 0 (b*I)‖ ≤ D)
    (hd : ∀ j, DiffContOnCl ℂ (fun z => u (j+1) z - u j z) (angularRectangle a (b+1)))
    (hedge : ∀ j z, z ∈ frontier (angularRectangle a (b+1)) → ‖u (j+1) z-u j z‖ ≤ D*4^j)
    (hbottom : ∀ j z, z ∈ frontier (angularRectangle a (b+1)) → z.im = 0 →
      ‖u (j+1) z-u j z‖ ≤ (D*4^j)*Real.exp (-Real.exp (4^j))) :
    ‖L‖ ≤ D * (1 + 20 * (1 + (freq*b - Real.log (1-Real.exp (-(2*freq)))))) := by
  let c := 1 - Real.exp (-(2*freq))
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hlog : Real.log c ≤ 0 := Real.log_nonpos hc.le (by dsimp [c]; linarith [Real.exp_pos (-(2*freq))])
  let s := freq*b - Real.log c
  have hs : 0 ≤ s := sub_nonneg.mpr (hlog.trans (mul_nonneg hf.le hb.le))
  apply norm_limit_of_dyadic_cutoff hs hD hlim hzero
  intro j
  have hz : (b:ℂ)*I ∈ angularRectangle a (b+1) := by
    change _ ∈ Ioo _ _ ∧ _ ∈ Ioo _ _
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_self, mul_one, add_zero, mem_Ioo]
    exact ⟨⟨neg_lt_zero.mpr ha, ha⟩, hb, by linarith⟩
  have h := norm_le_of_angular_rectangle (by linarith : 0 < b+1) hf hangle
    (Real.exp_nonneg (4^j)) (hd j) (hedge j) (hbottom j) (subset_closure hz)
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_self, mul_one, add_zero,
    Real.cos_zero, one_mul, add_sub_cancel_left] at h
  have hlow : Real.exp (4^j - s) ≤ Real.exp (4^j) * (Real.sinh freq / Real.sinh (freq*(b+1))) := by
    have heq : Real.exp (-s) = c * Real.exp (-(freq*b)) := by
      rw [show -s = Real.log c + -(freq*b) by dsimp [s]; ring, Real.exp_add, Real.exp_log hc]
    rw [sub_eq_add_neg, Real.exp_add, heq]
    exact mul_le_mul_of_nonneg_left (angular_harmonic_exponent_lower hf hb.le) (Real.exp_nonneg _)
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlow))
    (mul_nonneg hD (by positivity)))

end NonzeroQFT
end
