module

public import NonGaussianQFT.Fourier.Corners

/-! Coordinatewise comparison of the Fourier multiplier with the value
at a common reference frequency. The differences cancel all possible
singularities along the coordinate planes. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier

/-- Each spectral slice is nonnegative and decreases with dispersion.
Its product with the normal dispersion increases with dispersion. -/
def SpectrumComparison (S : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (θ : Fin 3 → ℝ) (i : Fin 3) (s t : ℝ), dispersion s ≤ dispersion t →
    0 ≤ S (Function.update θ i s) ∧
      S (Function.update θ i t) ≤ S (Function.update θ i s) ∧
      dispersion s * S (Function.update θ i s) ≤ dispersion t * S (Function.update θ i t)

variable {S : (Fin 3 → ℝ) → ℝ}

theorem SpectrumComparison.nonneg (h : SpectrumComparison S) (θ : Fin 3 → ℝ) : 0 ≤ S θ := by
  simpa using (h θ 0 (θ 0) (θ 0) le_rfl).1

private theorem norm_one_sub_pow (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖1 - z^n‖ ≤ n * ‖1 - z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ‖(1 - z^n) + z^n * (1 - z)‖ := by rw [pow_succ]; congr 1; ring
      _ ≤ ‖1 - z^n‖ + ‖z^n * (1 - z)‖ := norm_add_le _ _
      _ ≤ n * ‖1 - z‖ + ‖z^n * (1 - z)‖ := add_le_add_left ih _
      _ = _ := by rw [norm_mul, norm_pow, hz, one_pow, one_mul, Nat.cast_succ, add_mul, one_mul]

/-- A difference over `L` lattice spacings costs at most `L²` times the
single-step dispersion, including at a zero of that dispersion. -/
theorem dispersion_nat_mul_le (L : ℕ) (t : ℝ) :
    dispersion (L * t) ≤ (L : ℝ)^2 * dispersion t := by
  rw [← norm_one_sub_exp_sq, ← norm_one_sub_exp_sq, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_assoc, Complex.exp_natCast_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_one_sub_pow _ (Complex.norm_exp_ofReal_mul_I t) L) 2

/-- Replace all coordinates in succession, accumulating the same comparison
constant at each step. -/
private theorem replace_all (θ η : Fin 3 → ℝ) (d : Fin 3 → ℝ) (hd : ∀ i, 0 ≤ d i)
    {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ (u : Fin 3 → ℝ) (i : Fin 3), u i = θ i →
      S u * d i ≤ C * S (Function.update u i (η i))) :
    S θ * (∏ i, d i) ≤ C^3 * S η := by
  let f (I : Finset (Fin 3)) (i : Fin 3) := if i ∈ I then η i else θ i
  have h (I : Finset (Fin 3)) : S θ * (∏ i ∈ I, d i) ≤ C^I.card * S (f I) := by
    induction I using Finset.induction_on with
    | empty => simp [f]
    | @insert i I hi ih =>
      have he : f (insert i I) = Function.update (f I) i (η i) := by
        funext j
        by_cases hj : j = i <;> simp [f, hj]
      have hi' : f I i = θ i := by simp [f, hi]
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, he, pow_succ]
      calc
        _ = S θ * (∏ j ∈ I, d j) * d i := by ring
        _ ≤ C^I.card * S (f I) * d i := mul_le_mul_of_nonneg_right ih (hd i)
        _ ≤ _ := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hstep (f I) i hi') (pow_nonneg hC _)
  simpa [f] using h Finset.univ

/-- A common frequency of larger dispersion in each coordinate gives a
lower bound for the original value. -/
theorem SpectrumComparison.diagonal_le (h : SpectrumComparison S)
    {θ : Fin 3 → ℝ} {t : ℝ} (ht : ∀ i, dispersion (θ i) ≤ dispersion t) :
    S (fun _ => t) ≤ S θ := by
  have hstep (u : Fin 3 → ℝ) (i : Fin 3) (hi : u i = t) :
      S u * 1 ≤ 1 * S (Function.update u i (θ i)) := by
    rw [mul_one, one_mul]
    have hx := (h u i (θ i) t (ht i)).2.1
    rwa [← hi, Function.update_eq_self] at hx
  simpa using replace_all (S := S) (fun _ => t) θ (fun _ => 1) (fun _ => zero_le_one)
    zero_le_one hstep

private theorem SpectrumComparison.step (h : SpectrumComparison S)
    (u : Fin 3 → ℝ) (i : Fin 3) {t : ℝ} {A k : ℕ} (hA : 0 < A)
    (ht : (k : ℝ)^2 * dispersion t = 4) :
    S u * dispersion (↑(A*k) * u i) ≤ (4 * (A : ℝ)^2) * S (Function.update u i t) := by
  have hL : 0 ≤ dispersion (↑(A*k) * u i) := dispersion_nonneg _
  rcases le_total (dispersion (u i)) (dispersion t) with hi | hi
  · have hm := (h u i (u i) t hi).2.2
    rw [Function.update_eq_self] at hm
    calc
      _ ≤ S u * ((↑(A*k) : ℝ)^2 * dispersion (u i)) :=
        mul_le_mul_of_nonneg_left (dispersion_nat_mul_le _ _) (h.nonneg u)
      _ = (A : ℝ)^2 * (k : ℝ)^2 * (dispersion (u i) * S u) := by push_cast; ring
      _ ≤ (A : ℝ)^2 * (k : ℝ)^2 * (dispersion t * S (Function.update u i t)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by rw [← mul_assoc, mul_assoc ((A : ℝ)^2), ht, mul_comm _ 4]
  · have hm := (h u i t (u i) hi).2.1
    rw [Function.update_eq_self] at hm
    have hA' : 1 ≤ (A : ℝ) := by exact_mod_cast hA
    have hb : dispersion (↑(A*k) * u i) ≤ 4 * (A : ℝ)^2 := by
      unfold dispersion
      nlinarith [Real.neg_one_le_cos (↑(A*k) * u i)]
    rw [mul_comm (4 * (A : ℝ)^2)]
    exact mul_le_mul hm hb hL (h.nonneg _)

/-- Uniform upper comparison for the eight translated copies at spacing `A*k`.
It holds for all frequencies, without excluding the coordinate planes. -/
theorem SpectrumComparison.corners_le (h : SpectrumComparison S)
    {t : ℝ} {A k : ℕ} (hA : 0 < A) (ht : (k : ℝ)^2 * dispersion t = 4)
    (u : Profile) (θ : Fin 3 → ℝ) :
    S θ * ‖wave (corners (A*k) u) θ‖^2 ≤
      ((4 * (A : ℝ)^2)^3 * S (fun _ => t)) * ‖wave u θ‖^2 := by
  rw [norm_wave_corners_sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  apply replace_all θ (fun _ => t) _ (fun _ => dispersion_nonneg _) (by positivity)
  intro v i hi
  rw [← hi]
  exact h.step v i hA ht

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier
end
