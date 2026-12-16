module

public import IsingI.Magnetic.Cutoff
public import IsingI.Magnetic.Derivative
public import IsingI.Magnetic.Envelope

/-!
# Magnetic response at the susceptibility scale

The only graph input in this module is the finite-field anti-bubble
inequality with the visit weights chosen equal to the field profile.
All derivatives, the covariance bounds and the cutoff are derived here.
-/

@[expose] public section
noncomputable section
namespace IsingI.Magnetic

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent Record

section Finite
variable {D : Finset Site} (f : ↥D → ℝ)

/-- Mean response per unit source mass. -/
def mean (h : ℝ) := (Grid.graph D).fieldMean f h / (∑ i, f i)

/-- Differential susceptibility per unit source mass. -/
def susceptibility (h : ℝ) :=
  response f ((Grid.graph D).fieldCov f h) / (∑ i, f i)

theorem hasDerivAt_mean_response (h : ℝ) :
    HasDerivAt (mean f) (susceptibility f h) h :=
  (hasDerivAt_fieldMean (Grid.graph D) f h).div_const _

theorem mean_zero : mean f 0 = 0 := by rw [mean, fieldMean_zero, zero_div]

theorem mean_nonneg (hf : ∀ i, 0 ≤ f i) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ mean f h :=
  div_nonneg (grid_mean_nonneg f h hf hh) (Finset.sum_nonneg fun i _ => hf i)

theorem susceptibility_nonneg (hf : ∀ i, 0 ≤ f i) (h : ℝ) :
    0 ≤ susceptibility f h :=
  div_nonneg (response_nonneg _ _ hf (grid_cov_nonneg f h)) (Finset.sum_nonneg fun i _ => hf i)

/-- The finite graph inequality at `a=f`. -/
def AntiBubbleAt (h : ℝ) : Prop :=
  let g := Grid.graph D
  let F := g.fieldCov f h
  h ^ 3 / 27 * (∑ i, f i * (∑ j, f j * F i j) ^ 2) ^ 2 ≤
    (g.fieldMean f h - h * response f F) * mixedBubble f (g.corr Finset.univ) F

/-- After a weighted Cauchy inequality, the response defect is nonnegative
even when the mixed bubble vanishes. -/
private theorem defect_bound {h : ℝ} (hh : 0 < h) (hf : ∀ i, 0 ≤ f i)
    (hb : AntiBubbleAt f h) :
    let g := Grid.graph D
    let F := g.fieldCov f h
    let M := g.fieldMean f h
    let X := response f F
    let S := ∑ i, f i
    0 ≤ M - h * X ∧ h ^ 3 * X ^ 4 ≤ 27 * S ^ 2 * ((M - h * X) *
      mixedBubble f (g.corr Finset.univ) F) := by
  let g := Grid.graph D
  let F := g.fieldCov f h
  let M := g.fieldMean f h
  let X := response f F
  let S := ∑ i, f i
  let B := mixedBubble f (g.corr Finset.univ) F
  let T := ∑ i, f i * (∑ j, f j * F i j) ^ 2
  have hM : 0 ≤ M := grid_mean_nonneg f h hf hh.le
  have hB : 0 ≤ B := mixedBubble_nonneg _ _ _ hf (g.corr_nonneg _) (grid_cov_nonneg f h)
  have hsq : X ^ 2 ≤ S * T := response_sq_le f F hf
  have hc : h ^ 3 / 27 * T ^ 2 ≤ (M - h * X) * B := hb
  have ha : h ^ 3 * X ^ 4 ≤ 27 * S ^ 2 * ((M - h * X) * B) := by
    calc
      _ = h ^ 3 * (X ^ 2) ^ 2 := by ring
      _ ≤ h ^ 3 * (S * T) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hsq _) (by positivity)
      _ = 27 * S ^ 2 * (h ^ 3 / 27 * T ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  refine ⟨?_, ha⟩
  change 0 ≤ M - h * X
  by_contra! hn
  have hX : 0 < X := pos_of_mul_pos_right (by linarith only [hn, hM] : 0 < h * X) hh.le
  have hneg := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 27 * S ^ 2)
    (mul_nonpos_of_nonpos_of_nonneg hn.le hB)
  exact (not_lt_of_ge (ha.trans hneg)) (by positivity)

/-- Finite-volume form of the magnetic response inequality, with a cutoff
at any chosen displacement. This form avoids dividing by a bubble. -/
theorem response_cutoff (ν : CriticalState) {h : ℝ} (hh : 0 < h)
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1) (hS : 0 < ∑ i, f i)
    (hb : AntiBubbleAt f h) (L : ℕ) :
    h ^ 3 * susceptibility f h ^ 4 ≤ 27 * (mean f h - h * susceptibility f h) *
      (bubble ν L + axialCorrelation ν (L+1) * susceptibility f h) := by
  let g := Grid.graph D
  let F := g.fieldCov f h
  let M := g.fieldMean f h
  let X := response f F
  let S := ∑ i, f i
  let B := mixedBubble f (g.corr Finset.univ) F
  have hs : 0 < S := hS
  obtain ⟨hd, ha⟩ := defect_bound f hh hf hb
  have hB : B ≤ S * bubble ν L + axialCorrelation ν (L+1) * X :=
    mixedBubble_le ν f _ _ hf hf' (grid_cov_nonneg f h) (grid_cov_le f h)
      (grid_corr_le ν) L
  change h ^ 3 * (X / S) ^ 4 ≤ 27 * (M / S - h * (X / S)) *
    (bubble ν L + axialCorrelation ν (L+1) * (X / S))
  calc
    _ = (h ^ 3 * X ^ 4) / S ^ 4 := by rw [div_pow, mul_div_assoc]
    _ ≤ (27 * S ^ 2 * ((M - h * X) * (S * bubble ν L + axialCorrelation ν (L+1) * X))) /
        S ^ 4 := div_le_div_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hB hd) (by positivity))) (by positivity)
    _ = _ := by field_simp

end Finite

section Normalization

variable (ν : CriticalState) {D : Finset Site} (f : ↥D → ℝ) (R : ℕ)

/-- Magnetization in susceptibility units. -/
def normalized (t : ℝ) := mean f (t * baseField ν R) / amplitude ν R

/-- Derivative with respect to the dimensionless field. -/
def slope (t : ℝ) := susceptibility f (t * baseField ν R) / boxSusceptibility ν R

variable {R}

theorem hasDerivAt_normalized (hR : 0 < R) (t : ℝ) :
    HasDerivAt (normalized ν f R) (slope ν f R t) t := by
  have hd := HasDerivAt.comp t (hasDerivAt_mean_response f (t * baseField ν R))
    ((hasDerivAt_id' t).mul_const (baseField ν R))
  apply (hd.div_const (amplitude ν R)).congr_deriv
  rw [slope, ← baseField_mul_susceptibility ν hR]
  have := baseField_pos ν hR
  have := ν.boxSusceptibility_pos R
  field_simp

theorem normalized_zero (R : ℕ) : normalized ν f R 0 = 0 := by
  rw [normalized, zero_mul, mean_zero, zero_div]

theorem slope_nonneg (R : ℕ) (hf : ∀ i, 0 ≤ f i) (t : ℝ) : 0 ≤ slope ν f R t :=
  div_nonneg (susceptibility_nonneg f hf _) (ν.boxSusceptibility_pos R).le

private theorem scale_identity (hR : 0 < R) (t : ℝ) :
    t ^ 3 * slope ν f R t ^ 4 =
      (t * baseField ν R) ^ 3 * susceptibility f (t * baseField ν R) ^ 4 /
        (amplitude ν R * mass ν R) := by
  rw [slope, mass_eq_amplitude ν hR, ← baseField_mul_susceptibility ν hR]
  have := baseField_pos ν hR
  have := ν.boxSusceptibility_pos R
  field_simp

/-- Uniform differential estimate. The constant is fixed before the
finite domain, the source profile, the reference radius and the field. -/
theorem exists_differential_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Finset Site} (f : ↥D → ℝ),
      (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) → 0 < ∑ i, f i →
      ∀ R : ℕ, 0 < R → ∀ t : ℝ, 0 < t → AntiBubbleAt f (t * baseField ν R) →
        t ^ 3 * slope ν f R t ^ 4 ≤ C * normalized ν f R t *
          (loss ν R + Real.sqrt (slope ν f R t)) := by
  obtain ⟨K, hK, hcut⟩ := exists_cutoff ν
  refine ⟨27 * K, by positivity, fun {D} f hf hf' hS R hR t ht hb => ?_⟩
  let h := t * baseField ν R
  have hh : 0 < h := mul_pos ht (baseField_pos ν hR)
  have hd := susceptibility_nonneg f hf h
  have hm := mean_nonneg f hf hh.le
  have ha := amplitude_pos ν hR
  have hJ := mass_pos ν hR
  obtain ⟨L, _, hL⟩ := hcut R hR _ hd
  have hq : 0 ≤ axialCorrelation ν (L+1) := ν.spinCorrelation_nonneg _
  have hfull : 0 ≤ bubble ν L + axialCorrelation ν (L+1) * susceptibility f h :=
    add_nonneg (bubble_nonneg ν L) (mul_nonneg hq hd)
  rw [scale_identity ν f hR]
  apply (div_le_iff₀ (mul_pos ha hJ)).mpr
  calc
    _ ≤ _ := response_cutoff f ν hh hf hf' hS hb L
    _ ≤ 27 * mean f h * (K * mass ν R * (loss ν R + Real.sqrt (slope ν f R t))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hh.le hd))
        (by norm_num)) hL hfull (by positivity)
    _ = _ := by unfold normalized h; field_simp

/-- The dimensionless endpoint satisfies one of two algebraic inequalities.
The constants depend only on the critical state. -/
theorem exists_alternative :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Finset Site} (f : ↥D → ℝ),
      (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) → 0 < ∑ i, f i →
      (∀ h : ℝ, 0 < h → AntiBubbleAt f h) →
      ∀ R : ℕ, 0 < R → ∀ t : ℝ, 0 < t →
        normalized ν f R t ^ 3 ≤ (2 * C * 7 ^ 4) * loss ν R * t ∨
        normalized ν f R t ^ 5 ≤ ((2 * C) ^ 2 * 7 ^ 7) * t := by
  obtain ⟨C, hC, hd⟩ := exists_differential_bound ν
  refine ⟨C, hC, fun {D} f hf hf' hS hb R hR t ht => ?_⟩
  exact response_alternative hC (loss_pos ν hR).le (hasDerivAt_normalized ν f hR)
    (normalized_zero ν f R) (fun x _ => slope_nonneg ν f R hf x)
    (fun x hx => hd f hf hf' hS R hR x hx (hb _ (mul_pos hx (baseField_pos ν hR)))) ht

end Normalization
end IsingI.Magnetic
end
