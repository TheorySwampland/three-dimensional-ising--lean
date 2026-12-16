module

public import UniqueCFT.Entropy.WordPureTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mutual information with the full commutant

For a finite matrix factor in a pure vector state the mutual information
with its full commutant is twice the marginal entropy. The proof uses the
optimal test constructed from the vacuum projection and works even if
the marginal has a kernel.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Set MeasureTheory Kosaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {n : ℕ} {Ω : H} {t : ℝ}

namespace Chart

variable (e : Chart A n)

private theorem scalar_identity (ht : 0 < t) (r : ℝ) (z : ℂ) :
    z = (t : ℂ) * (((1 / (t + r ^ 2) : ℝ) : ℂ) * z) +
      (((1 / (t + r ^ 2) : ℝ) : ℂ) * r) * (r * z) := by
  have hp : t + r^2 ≠ 0 := by positivity
  have hn : (t : ℂ) + (r : ℂ)^2 ≠ 0 := by exact_mod_cast hp
  simp only [Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_pow]
  field_simp

theorem pure_resolvent (hΩ : ‖Ω‖ = 1) (hd : e.spectrum.Diagonal Ω) (ht : 0 < t) :
    resolvent Ω A A.commutant t =
      ∑ i, e.spectrum.weights Ω i / (t + e.spectrum.weights Ω i ^ 2) := by
  let w (i : Fin n) := 1 / (t + e.spectrum.weights Ω i ^ 2)
  let u := e.pureTest Ω w
  have hc : Apart A A.commutant := by rw [Apart, VonNeumannAlgebra.commutant_commutant]
  have he (v : Trial A A.commutant) :
      inner ℂ Ω (v.joint Ω) = (t : ℂ) * inner ℂ (u.joint Ω) (v.joint Ω) +
        inner ℂ (v.reference Ω) (u.reference Ω) := by
    have hu : Ω = ∑ i, e.unit i i Ω := by rw [← sum_apply, e.sum_diag]; rfl
    conv_lhs => arg 2; rw [hu]
    rw [e.pureTest_joint hΩ, e.pureTest_reference hd]
    have hi (s : ℂ) (i : Fin n) :
        inner ℂ (v.reference Ω) (s • e.row Ω i) = s * inner ℂ (v.reference Ω) (e.row Ω i) :=
      inner_smul_right (v.reference Ω) (e.row Ω i) s
    simp only [sum_inner, inner_sum, hi, inner_smul_left, e.row_inner hd hc, Complex.conj_ofReal,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => scalar_identity ht (e.spectrum.weights Ω i) _
  have hh := u.stationary hΩ ht (fun v => by
    rw [he v, Complex.add_re, Complex.re_ofReal_mul])
  rw [hh, e.pureTest_joint hΩ, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, ← expect_apply, e.expect_unit hd, ite_eq_left rfl,
    Complex.re_ofReal_mul, Complex.ofReal_re]
  unfold w
  ring

private theorem atom_integral {p : ℝ} (hp : 0 ≤ p) :
    IntegrableOn (fun t => p * (1 / (p^2+t) - 1 / (1+t))) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), p * (1 / (p^2+t) - 1 / (1+t))) = -2 * (p * Real.log p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have hn := pow_pos hp 2
  refine ⟨(Kosaki.integrableOn_sub hn).const_mul _, ?_⟩
  rw [integral_const_mul, Kosaki.integral_sub hn, Real.log_pow]
  push_cast
  ring

theorem pure_information (hΩ : ‖Ω‖ = 1) (hd : e.spectrum.Diagonal Ω) :
    mutualInfo Ω A A.commutant = 2 * e.spectrum.entropy Ω := by
  let p := e.spectrum.weights Ω
  let f (i : Fin n) (t : ℝ) := p i * (1 / (p i ^ 2 + t) - 1 / (1+t))
  have he : EqOn (integrand (resolvent Ω A A.commutant)) (fun t => ∑ i, f i t) (Ioi 0) := by
    intro t ht
    have h (i : Fin n) : f i t = p i / (t + (p i)^2) - p i * (1/(1+t)) := by
      unfold f
      rw [mul_sub, add_comm (p i ^ 2), ← mul_div_assoc, mul_one]
    simp only [integrand, e.pure_resolvent hΩ hd ht, h, Finset.sum_sub_distrib,
      ← Finset.sum_mul, p, e.spectrum.sum_weights hΩ, one_mul]
  have hp (i : Fin n) : 0 ≤ p i := (e.ray i).weight_nonneg Ω
  unfold mutualInfo entropyIntegral
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_finsetSum _ (fun i _ => (atom_integral (hp i)).1), Spectrum.entropy,
    mul_neg, ← neg_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (atom_integral (hp i)).2

end Chart

theorem Factor.full_information (ha : Factor A) (hΩ : ‖Ω‖ = 1) :
    mutualInfo Ω A A.commutant = 2 * factorEntropy Ω A := by
  obtain ⟨n, _, ⟨e⟩⟩ := ha
  obtain ⟨f, hf⟩ := Chart.exists_diagonal_chart Ω e
  rw [hf.factor_eq, f.pure_information hΩ hf]

theorem Factor.mutual_le_twice (ha : Factor A) (hΩ : ‖Ω‖ = 1) (hab : Apart A B) :
    mutualInfo Ω A B ≤ 2 * factorEntropy Ω A :=
  (ha.mutual_mono hΩ hab.symm (by rw [Apart, VonNeumannAlgebra.commutant_commutant])).trans_eq
    (ha.full_information hΩ)

end UniqueCFT.Entropy.PulseWord.Algebra
end
