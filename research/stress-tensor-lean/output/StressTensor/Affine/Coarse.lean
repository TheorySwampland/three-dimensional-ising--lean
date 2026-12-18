module

public import StressTensor.Affine.Estimate

/-! A fixed relative coarse width is allowed to have a fixed cutoff.
The intervening scales use the natural power cutoff. The final coarse
width need not be a power of three times the initial odd width. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter StressTensor.Unit
open scoped Topology

/-- A family of small but fixed relative widths at which the continuum
limit is approximated. This asks for no moving-width convergence. -/
def CoarseLimit (X : ℝ → ℕ → ℝ → ℝ) (ω L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, 0 < c →
    ∃ α : ℝ, 0 < α ∧ ∃ (M : ℝ) (t : ℝ → ℕ), ∀ᶠ R : ℝ in atTop,
      Odd (t R) ∧ α ≤ (t R : ℝ) / R ∧ (t R : ℝ) / R ≤ c ∧
      (R / t R)^ω ≤ M ∧ (t R : ℝ) * M ≤ R / 16 ∧ |X R (t R) M - L| ≤ ε

def geometric (η R s : ℝ) := (s / R) ^ η
def rigid (κ R s : ℝ) := (R / s) ^ 4 * s ^ (-κ)

variable {c r R s t M B ω η κ : ℝ} {X : ℝ → ℕ → ℝ → ℝ}

theorem geometric_mono (hη : 0 < η) (hR : 0 < R) (hs : 0 < s) (hst : s ≤ t) :
    geometric η R s ≤ geometric η R t :=
  Real.rpow_le_rpow (div_pos hs hR).le (div_le_div_of_nonneg_right hst hR.le) hη.le

theorem rigid_mono (hκ : 0 < κ) (hR : 0 < R) (hs : 0 < s) (hst : s ≤ t) :
    rigid κ R t ≤ rigid κ R s := by
  have ht := hs.trans_le hst
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left hR.le hs hst) _)
    (Real.rpow_le_rpow_of_nonpos hs hst (neg_nonpos.mpr hκ.le)) (by positivity) (by positivity)

theorem rigid_triple (hκ : 0 < κ) (hR : 0 < R) (hs : 0 < s) :
    2 * rigid κ R (3*s) ≤ rigid κ R s := by
  unfold rigid
  have hh := Real.rpow_le_rpow_of_nonpos hs (show s ≤ 3*s by linarith)
    (neg_nonpos.mpr hκ.le)
  rw [← mul_assoc, show R / (3*s) = (R/s)/3 by field_simp, div_pow]
  exact mul_le_mul (by linarith only [show 0 ≤ (R/s)^4 by positivity]) hh
    (by positivity) (by positivity)

def factor (η : ℝ) := 3 * (3 : ℝ)^η / ((3 : ℝ)^η - 1)

theorem factor_pos (hη : 0 < η) : 0 < factor η :=
  div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hη))

theorem geometric_triple (hη : 0 < η) (hR : 0 < R) (hs : 0 < s) :
    factor η * (geometric η R (3*s) - geometric η R s) =
      3 * geometric η R (3*s) := by
  have hn := (sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ)<3) hη)).ne'
  unfold factor geometric
  rw [mul_div_assoc 3 s R, Real.mul_rpow (by norm_num) (by positivity)]
  field_simp

theorem small_cutoff (hω : 0 < ω) (hω' : ω < 1) (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ a ≤ c ∧ a ≤ 1 ∧ ∀ R s : ℝ, 0 < R → 0 < s → s / R ≤ a →
      4 ≤ (R / s)^ω ∧ s * (R / s)^ω ≤ R / 16 := by
  obtain ⟨d,hd,hc',hf⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (((tendsto_inv_atTop_zero.eventually_le_const hc).and
      ((tendsto_rpow_atTop hω).eventually (eventually_ge_atTop 4))).and
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hω')).eventually_le_const
        (by norm_num : (0:ℝ) < 1/16)))).exists
  have hp := zero_lt_one.trans_le hd
  refine ⟨d⁻¹, by positivity, hc'.1, inv_le_one_of_one_le₀ hd, ?_⟩
  intro R s hR hs h
  have h₁ : d ≤ R / s := by
    simpa only [one_div, inv_div, inv_inv] using one_div_le_one_div_of_le (div_pos hs hR) h
  refine ⟨hc'.2.trans (Real.rpow_le_rpow hp.le h₁ hω.le), ?_⟩
  have h₂ := Real.rpow_le_rpow (div_pos hs hR).le h (sub_nonneg.mpr hω'.le)
  rw [← cutoff_ratio hR hs, Real.inv_rpow hp.le, ← Real.rpow_neg hp.le] at h₂
  linarith only [(div_le_iff₀ hR).mp (h₂.trans hf)]

/-- A single comparison, including a possibly larger terminal cutoff. -/
def Short (X : ℝ → ℕ → ℝ → ℝ) (ω η κ B r c : ℝ) : Prop :=
  ∀ (R : ℝ) (s t : ℕ) (M : ℝ), 1 ≤ R → Odd s → Odd t →
    r ≤ (s : ℝ) → (s : ℝ) ≤ t → (t : ℝ) ≤ 3 * s → (t : ℝ) / R ≤ c →
    (R / t)^ω ≤ M → (t : ℝ) * M ≤ R/16 →
    |X R t M - X R s ((R/s)^ω)| ≤ B * (3 * geometric η R t + rigid κ R s)

theorem short_of_window (hx : WindowComparison X η κ) (hω : 0 < ω) (hω' : ω < 1) :
    ∃ B r c : ℝ, 0 ≤ B ∧ 0 < c ∧ Short X ω η κ B r c ∧
      ∀ R s : ℝ, 0 < R → 0 < s → s/R ≤ c → s*(R/s)^ω ≤ R/16 := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((3 + η) / ω)
  have he : 3 + η ≤ ω * n := ((div_lt_iff₀' hω).mp hn).le
  obtain ⟨B,r,c,hB,hc,hx'⟩ := hx n
  obtain ⟨a,ha,hac,ha',hf⟩ := small_cutoff hω hω' hc
  refine ⟨B,r,a,hB,ha,?_,fun R s hR hs h => (hf R s hR hs h).2⟩
  intro R s t M hR hs ht hr hst hq hsm hM hm
  have hp := zero_lt_one.trans_le hR
  have hsp : (0 : ℝ) < s := by exact_mod_cast hs.pos
  have htp := hsp.trans_le hst
  have haa := hf R s hp hsp ((div_le_div_of_nonneg_right hst hp.le).trans hsm)
  have hbb := hf R t hp htp hsm
  apply (hx' R s t _ M ⟨hR, hs, ht, hr, hst, hq, hsm.trans hac, haa.1,
    hbb.1.trans hM, haa.2, hm⟩).trans
  apply mul_le_mul_of_nonneg_left _ hB
  have ht' := tail_loss hp le_rfl hsp hst (hsm.trans ha') hω he
  have hm' := Real.rpow_le_rpow_of_nonpos (show 0 < (R / (t:ℝ))^ω by positivity)
    hM (show -(n:ℝ) ≤ 0 by simp)
  have hu := mul_le_mul_of_nonneg_left hm' (show 0 ≤ (R / (t:ℝ))^3 by positivity)
  have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left hp.le hsp hst) 4) (show 0 ≤ (s : ℝ)^(-κ) by positivity)
  unfold loss geometric rigid
  linarith only [ht', hu, hv]

end StressTensor.Affine
end
