module

public import UniqueCFT.Conformal.Domain.Window

/-! Finite differences of a contraction heat semigroup. A real-time
window gains a full power of the relative heat parameter at every
difference. This step involves the time group only. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter MeasureTheory Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Positive-time evolution paired with a real-time unitary group. -/
structure Heat (U : OneParameterUnitaryGroup E) where
  T : ℝ → E →L[ℝ] E
  zero : ∀ x, T 0 x = x
  add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, T (s + t) x = T s (T t x)
  contract : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖T t x‖ ≤ ‖x‖
  commute : ∀ t : ℝ, 0 ≤ t → ∀ s x, T t (U.U s x) = U.U s (T t x)
  derivative : ∀ x ∈ U.generatorDomain, ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt (fun s => T s x) (-(T t (energy U x))) (Ici 0) t

namespace Heat

variable {U : OneParameterUnitaryGroup E} (S : Heat U) {t h u : ℝ}

/-- One heat difference is controlled by the generator on its domain. -/
theorem sub_le (ht : 0 ≤ t) {x : E} (hx : x ∈ U.generatorDomain) :
    ‖x - S.T t x‖ ≤ t * ‖energy U x‖ := by
  have he := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (S.derivative x hx) (fun s hs => by
      rw [norm_neg]
      exact S.contract s hs _) (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht)
  simpa only [S.zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht, mul_comm,
    norm_sub_rev x] using he

/-- The jth power of the difference between identity and heat evolution. -/
def difference (t : ℝ) : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | j+1 => difference t j - (S.T t).comp (difference t j)

@[simp] theorem difference_zero (t : ℝ) (x : E) : S.difference t 0 x = x := rfl

theorem difference_succ (t : ℝ) (j : ℕ) (x : E) :
    S.difference t (j + 1) x = S.difference t j x - S.T t (S.difference t j x) := rfl

theorem difference_orbit (ht : 0 ≤ t) (j : ℕ) (s : ℝ) (x : E) :
    S.difference t j (U.U s x) = U.U s (S.difference t j x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [difference_succ, difference_succ, ih, S.commute _ ht, map_sub]

theorem difference_window (ht : 0 ≤ t) (j : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (h : ℝ) (x : E) :
    S.difference t j (window U f h x) = window U f h (S.difference t j x) := by
  unfold window
  rw [← (S.difference t j).integral_comp_comm (integrable_window U hf hc h x)]
  simp only [map_smul, S.difference_orbit ht]

/-- Time smoothing controls every order of heat difference, with no
unbounded generator applied to the initial vector. -/
theorem norm_difference_window (hh : 0 < h) (hu : 0 ≤ u) (j : ℕ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : E) :
    ‖S.difference (h * u) j (window U f h x)‖ ≤
      u ^ j * (∫ s : ℝ, |iteratedDeriv j f s|) * ‖x‖ := by
  induction j generalizing f with
  | zero => simpa using norm_window U f h x
  | succ j ih =>
    have ht := mul_nonneg hh.le hu
    have hf₁ := hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    rw [difference_succ, S.difference_window ht j hf.continuous hc]
    refine (S.sub_le ht (window_mem U hf₁ hc hh.ne' _)).trans ?_
    rw [energy_window U hf₁ hc hh.ne', norm_smul, norm_inv, Complex.norm_I,
      inv_one, one_mul, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    rw [← S.difference_window ht j (hf.continuous_deriv (by simp)) hc.deriv]
    have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (ih hd hc.deriv) hu).trans_eq ?_)
    · apply le_of_eq
      field_simp
    · rw [iteratedDeriv_succ', pow_succ]
      ring

end Heat
end UniqueCFT.Diamond.Domain
end
