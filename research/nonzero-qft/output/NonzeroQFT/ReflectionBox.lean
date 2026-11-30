module

public import NonzeroQFT.ReflectionLimit
public import NonzeroQFT.SelectionSymmetry
public import NonzeroQFT.FreeState

/-! Site-plane reflection positivity of the free nearest-neighbor box. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- With the middle layer fixed, every bond lies wholly in one of the two
closed half-spaces. Its energy is additive in the two independent halves. -/
private theorem energy_cross {r : ℕ} (z : ZeroBoxConfig r) (p n b : PositiveBoxConfig r) :
    freeEnergyForward (glueBoxConfig z p n) + freeEnergyForward (glueBoxConfig z b b) =
      freeEnergyForward (glueBoxConfig z p b) + freeEnergyForward (glueBoxConfig z b n) := by
  simp only [freeEnergyForward, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  let y := x.val + Pi.single j (1 : ℤ)
  have hstep : y 0 = x.val 0 + (if 0 = j then 1 else 0) := by
    simp [y, Pi.single_apply]
  by_cases hx : 0 ≤ x.val 0
  · have hy : 0 ≤ y 0 := by rw [hstep]; split <;> omega
    rw [localSpin_glueBoxConfig_eq_of_nonneg z p n b x.val hx,
      localSpin_glueBoxConfig_eq_of_nonneg z p n b y hy,
      localSpin_glueBoxConfig_eq_of_nonneg z b b n x.val hx,
      localSpin_glueBoxConfig_eq_of_nonneg z b b n y hy]
  · have hy : y 0 ≤ 0 := by rw [hstep]; split <;> omega
    rw [localSpin_glueBoxConfig_eq_of_nonpos z p b n x.val (le_of_not_ge hx),
      localSpin_glueBoxConfig_eq_of_nonpos z p b n y hy,
      localSpin_glueBoxConfig_eq_of_nonpos z b p b x.val (le_of_not_ge hx),
      localSpin_glueBoxConfig_eq_of_nonpos z b p b y hy, add_comm]

/-- Conditioned on the middle layer, the reflected halves have identical Gibbs
weights and factorize. The reference half-configuration cancels from the ratio. -/
theorem weight_free_factor {r : ℕ} (β : ℝ) (z : ZeroBoxConfig r) (p n b : PositiveBoxConfig r) :
    weight β .free (glueBoxConfig z p n) =
      weight β .free (glueBoxConfig z p b) * weight β .free (glueBoxConfig z n b) /
        weight β .free (glueBoxConfig z b b) := by
  have hb : weight β .free (glueBoxConfig z b b) ≠ 0 := (Real.exp_pos _).ne'
  apply (eq_div_iff hb).2
  have hflip := weight_free_reflectionBoxSite β (glueBoxConfig z b n)
  rw [glueBoxConfig_reflect] at hflip
  rw [hflip]
  simp only [weight_eq_exp_freeEnergyForward, ← Real.exp_add, ← mul_add]
  rw [energy_cross]

private theorem layer_square {P : Type} [Fintype P] (A : P → ℂ) (w : P → ℝ) (d : ℝ) :
    (∑ p, ∑ n, starRingEnd ℂ (A n) * A p * ((w p * w n / d : ℝ) : ℂ)) =
      ((Complex.normSq (∑ p, A p * (w p : ℂ)) / d : ℝ) : ℂ) := by
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul, Finset.sum_div, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  simp [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv]

/-- Each middle-layer contribution to the unnormalized reflected expectation
is the squared modulus of a half-box expectation divided by a positive weight. -/
theorem freeBox_reflected_pairing (β : ℝ) (r : ℕ) (A : BoxConfig r → ℂ)
    (hA : ∀ σ τ, (∀ z : ↥(box r), 0 < z.val 0 → σ z = τ z) → A σ = A τ) :
    let q := (∑ σ, starRingEnd ℂ (A (σ ∘ reflectionBoxSite r)) * A σ *
      (weight β .free σ : ℂ)) / (∑ σ : BoxConfig r, (weight β .free σ : ℂ))
    q.im = 0 ∧ 0 ≤ q.re := by
  classical
  let b : PositiveBoxConfig r := fun _ => false
  let obs (z : ZeroBoxConfig r) (p : PositiveBoxConfig r) := A (glueBoxConfig z p b)
  let w (z : ZeroBoxConfig r) (p : PositiveBoxConfig r) := weight β .free (glueBoxConfig z p b)
  let v (z : ZeroBoxConfig r) :=
    Complex.normSq (∑ p, obs z p * (w z p : ℂ)) / w z b
  have obs_eq (z : ZeroBoxConfig r) (p n : PositiveBoxConfig r) :
      A (glueBoxConfig z p n) = obs z p := by
    apply hA
    intro x hx
    rw [glueBoxConfig_pos _ _ _ x hx, glueBoxConfig_pos _ _ _ x hx]
  have hnum : (∑ σ, starRingEnd ℂ (A (σ ∘ reflectionBoxSite r)) * A σ *
      (weight β .free σ : ℂ)) = ((∑ z, v z : ℝ) : ℂ) := by
    rw [sum_boxConfig_eq_sum_glueBoxConfig, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro z _
    refine Eq.trans ?_ (layer_square (obs z) (w z) (w z b))
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro n _
    rw [glueBoxConfig_reflect, obs_eq z n p, obs_eq z p n, weight_free_factor β z p n b]
  dsimp only
  rw [hnum, ← Complex.ofReal_sum, ← Complex.ofReal_div]
  refine ⟨rfl, div_nonneg (Finset.sum_nonneg fun z _ => ?_) (freeBoxWeight_sum_pos β r).le⟩
  exact div_nonneg (Complex.normSq_nonneg _) (Real.exp_pos _).le

/-- The site-plane inequality for continuous positive-time observables of any
free thermodynamic limit, at any inverse temperature. -/
theorem IsFreeBoundaryState.spin_reflection_positive {β : ℝ}
    {ν : MeasureTheory.ProbabilityMeasure SpinConfiguration} (h : IsFreeBoundaryState β ν) :
    LatticeSpinReflectionPositive ν :=
  h.latticeSpinReflectionPositive (freeBox_reflected_pairing β)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
