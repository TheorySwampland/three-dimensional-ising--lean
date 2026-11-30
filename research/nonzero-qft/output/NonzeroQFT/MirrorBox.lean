module

public import NonzeroQFT.MirrorSplit
public import NonzeroQFT.FreeState

/-! Conditional factorization and reflection positivity of a free box for any native site mirror. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit
namespace LatticeMirror

/-- With the middle layer fixed, every bond lies wholly in one of the two
closed half-spaces. Its energy is additive in the two independent halves. -/
private theorem energy_cross (m : LatticeMirror) {r : ℕ} (z : m.ZeroConfig r) (p n b : m.PositiveConfig r) :
    freeEnergyForward (m.glue z p n) + freeEnergyForward (m.glue z b b) =
      freeEnergyForward (m.glue z p b) + freeEnergyForward (m.glue z b n) := by
  simp only [freeEnergyForward, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  let y := x.val + Pi.single j (1 : ℤ)
  rcases m.edge x.val j with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [m.localSpin_glue_eq_of_nonneg z p n b x.val hx,
      m.localSpin_glue_eq_of_nonneg z p n b y hy,
      m.localSpin_glue_eq_of_nonneg z b b n x.val hx,
      m.localSpin_glue_eq_of_nonneg z b b n y hy]
  · rw [m.localSpin_glue_eq_of_nonpos z p b n x.val hx,
      m.localSpin_glue_eq_of_nonpos z p b n y hy,
      m.localSpin_glue_eq_of_nonpos z b p b x.val hx,
      m.localSpin_glue_eq_of_nonpos z b p b y hy, add_comm]

/-- Conditioned on the middle layer, the reflected halves have identical Gibbs
weights and factorize. The reference half-configuration cancels from the ratio. -/
theorem weight_factor (m : LatticeMirror) {r : ℕ} (β : ℝ) (z : m.ZeroConfig r) (p n b : m.PositiveConfig r) :
    weight β .free (m.glue z p n) =
      weight β .free (m.glue z p b) * weight β .free (m.glue z n b) /
        weight β .free (m.glue z b b) := by
  have hb : weight β .free (m.glue z b b) ≠ 0 := (Real.exp_pos _).ne'
  apply (eq_div_iff hb).2
  have hflip := m.weight_invariant r β (m.glue z b n)
  change weight β .free (m.glue z b n ∘ m.boxSite r) = weight β .free (m.glue z b n) at hflip
  rw [m.glue_reflect] at hflip
  rw [hflip]
  simp only [weight_eq_exp_freeEnergyForward, ← Real.exp_add, ← mul_add]
  rw [m.energy_cross]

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
theorem freeBox_reflected_pairing (m : LatticeMirror) (β : ℝ) (r : ℕ) (A : BoxConfig r → ℂ)
    (hA : ∀ σ τ, (∀ z : ↥(box r), 0 < m.height z.val → σ z = τ z) → A σ = A τ) :
    let q := (∑ σ, starRingEnd ℂ (A (σ ∘ m.boxSite r)) * A σ *
      (weight β .free σ : ℂ)) / (∑ σ : BoxConfig r, (weight β .free σ : ℂ))
    q.im = 0 ∧ 0 ≤ q.re := by
  classical
  let b : m.PositiveConfig r := fun _ => false
  let obs (z : m.ZeroConfig r) (p : m.PositiveConfig r) := A (m.glue z p b)
  let w (z : m.ZeroConfig r) (p : m.PositiveConfig r) := weight β .free (m.glue z p b)
  let v (z : m.ZeroConfig r) :=
    Complex.normSq (∑ p, obs z p * (w z p : ℂ)) / w z b
  have obs_eq (z : m.ZeroConfig r) (p n : m.PositiveConfig r) :
      A (m.glue z p n) = obs z p := by
    apply hA
    intro x hx
    rw [m.glue_pos _ _ _ x hx, m.glue_pos _ _ _ x hx]
  have hnum : (∑ σ, starRingEnd ℂ (A (σ ∘ m.boxSite r)) * A σ *
      (weight β .free σ : ℂ)) = ((∑ z, v z : ℝ) : ℂ) := by
    rw [m.sum_boxConfig_eq_sum_glue, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro z _
    refine Eq.trans ?_ (layer_square (obs z) (w z) (w z b))
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro n _
    rw [m.glue_reflect, obs_eq z n p, obs_eq z p n, m.weight_factor β z p n b]
  dsimp only
  rw [hnum, ← Complex.ofReal_sum, ← Complex.ofReal_div]
  refine ⟨rfl, div_nonneg (Finset.sum_nonneg fun z _ => ?_) (freeBoxWeight_sum_pos β r).le⟩
  exact div_nonneg (Complex.normSq_nonneg _) (Real.exp_pos _).le

end LatticeMirror
end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
