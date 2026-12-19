module

public import StressTensor.IsingIII.Score.Gram
public import StressTensor.IsingIII.Score.Cross
import StressTensor.Measurement.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed finite family of distinct centers can be resolved by a
single sufficiently small common scale. Off-diagonal terms then cost
at most one extra unit in each row of the covariance matrix. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology
open StressTensor.Shear.Fusion (transport)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
  {R : WightmanFamily 2} {Δ : ℝ} {v : Fin 3 → RealTest}

variable {f g : RealTest} {m : ℕ}

private theorem crossing_zero (h : IsMagneticCFTLimit ν z μ R Δ)
    (hf : Window f) (hg : Window g) {p q : Point 2} (hpq : p ≠ q) :
    Tendsto (fun s : Set.Ioi (0 : ℝ) =>
      (s.val ^ (2 * Δ)) ^ 2 * crossing μ (transport p s.property f) (transport p s.property g)
        (transport q s.property f) (transport q s.property g)) atBot (𝓝 0) := by
  have ht {u w : RealTest} (hu : Window u) (hw : Window w) :=
    cross_zero h (Measurement.dimension_pos h) hpq hu.compact hw.compact
      hu.nonneg hw.nonneg hu.mass hw.mass
  have he (a b c : ℝ) : a ^ 2 * (b * c) = (a * b) * (a * c) := by ring
  simp only [crossing, mul_add, he]
  simpa only [mul_zero, add_zero] using
    ((ht hf hf).mul (ht hg hg)).add ((ht hf hg).mul (ht hg hf))

/-- Once the centers have been fixed, all off-diagonal upper bounds
hold simultaneously along the same scale filter. -/
theorem gram_off_diagonal (h : IsMagneticCFTLimit ν z μ R Δ)
    (hf : Window f) (hg : Window g) {p : Fin m → Point 2} (hp : Function.Injective p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : Set.Ioi (0 : ℝ) in atBot, ∀ i j, i ≠ j →
      (s.val ^ (2 * Δ)) ^ 2 *
        gram μ (transport (p i) s.property f) (transport (p i) s.property g)
          (transport (p j) s.property f) (transport (p j) s.property g) ≤ ε := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ hne => (hne hij).elim
  filter_upwards [(crossing_zero h hf hg (hp.ne hij)).eventually_lt_const hε] with s hs
  exact fun _ => (mul_le_mul_of_nonneg_left
    (gram_transport_bound h hf hg (p i) (p j) s.property) (sq_nonneg _)).trans hs.le

/-- The sum of all covariances grows at most linearly in the number of
centers when the off-diagonal entries are each bounded above by `1 / m`. -/
theorem matrix_bound (hm : 0 < m) (A : Fin m → Fin m → ℝ) {B : ℝ}
    (hd : ∀ i, A i i ≤ B) (ho : ∀ i j, i ≠ j → A i j ≤ (m : ℝ)⁻¹) :
    ∑ i, ∑ j, A i j ≤ (m : ℝ) * (B + 1) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrow (i : Fin m) : ∑ j, A i j ≤ B + 1 := by
    calc
      _ ≤ ∑ j : Fin m, ((if i = j then B else 0) + (m : ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases he : i = j
        · subst j
          simp only [ite_true]
          exact (hd i).trans (le_add_of_nonneg_right (by positivity))
        rw [ite_eq_right he, zero_add]
        exact ho i j he
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm'.ne', ite_eq_left (Finset.mem_univ i)]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)

/-- A linear lower bound on the response and a linear upper bound on the
variance contradict any prescribed finite second-moment budget. -/
theorem large_response {M B c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hm : 0 < m)
    (hn : M * (B + 1) / c ^ 2 < m) (a : Fin m → ℝ) (ha : ∀ i, c ≤ a i)
    (A : Fin m → Fin m → ℝ) (hd : ∀ i, A i i ≤ B)
    (ho : ∀ i j, i ≠ j → A i j ≤ (m : ℝ)⁻¹) :
    M * (∑ i, ∑ j, A i j) < (∑ i, a i) ^ 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum : (m : ℝ) * c ≤ ∑ i, a i := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
  calc
    _ ≤ M * (m * (B + 1)) := mul_le_mul_of_nonneg_left (matrix_bound hm A hd ho) hM
    _ = (m : ℝ) * (M * (B + 1)) := by ring
    _ < (m : ℝ) * (m * c ^ 2) :=
      mul_lt_mul_of_pos_left ((div_lt_iff₀ (sq_pos_of_pos hc)).mp hn) hm'
    _ = ((m : ℝ) * c) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (mul_pos hm' hc).le hsum _

end StressTensor.IsingIII.Score
end
