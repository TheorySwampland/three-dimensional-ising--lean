module

public import NonzeroQFT.HankelSpectrum
public import NonGaussianQFT.Fourier.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! The Abel sum of a bounded Hankel-positive sequence is a positive mixture of Poisson
kernels. The two orders in the frequency variable follow from the same integral formula. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier

open MeasureTheory

/-- Site and bond reflection positivity give positivity at every delay. -/
theorem hankelPositive_of_two_delays {a : ℕ → ℝ}
    (hh : ∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (c : ι → ℝ) (n : ℕ), n ≤ 1 →
      0 ≤ ∑ i, ∑ j, c i * c j * a (n + d i + d j)) :
    HankelPositive a := by
  intro ι _ d c n
  apply (hh ι (fun i => n / 2 + d i) c (n % 2) (by omega)).trans_eq
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show n % 2 + (n / 2 + d i) + (n / 2 + d j) = n + d i + d j by omega]

/-- It suffices to test the two consecutive Hankel matrices on their leading finite
blocks. Group equal time labels before applying the matrix inequality. -/
theorem hankelPositive_of_fin {a : ℕ → ℝ}
    (hh : ∀ (n : ℕ), n ≤ 1 → ∀ (N : ℕ) (c : Fin N → ℝ),
      0 ≤ ∑ i, ∑ j, c i * c j * a (i.val + j.val + n)) :
    HankelPositive a := by
  apply hankelPositive_of_two_delays
  intro ι _ d c n hn
  let N := Finset.univ.sup d + 1
  let e (i : ι) : Fin N := ⟨d i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩
  let x (k : Fin N) := ∑ i, if e i = k then c i else 0
  have collect (f : Fin N → ℝ) : (∑ k, x k * f k) = ∑ i, c i * f (e i) := by
    simp only [x, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  apply (hh n hn N x).trans_eq
  simp_rw [mul_assoc, ← Finset.mul_sum, collect]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [e]
  rw [show d i + d j + n = n + d i + d j by omega]

/-- Abel-regularized cosine transform of the even extension of a half-line sequence.
The subtraction counts the origin once. -/
def hankelAbel (a : ℕ → ℝ) (ρ s : ℝ) : ℝ :=
  2 * (∑' n : ℕ, a n * Real.cos (s * n) * ρ ^ n) - a 0

/-- The constant coefficient plus the positive-time cosine series. -/
theorem hankelAbel_eq {a : ℕ → ℝ} (hb : ∃ M : ℝ, ∀ n, |a n| ≤ M)
    {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1) (s : ℝ) :
    hankelAbel a ρ s = a 0 + 2 * ∑' n : ℕ,
      ρ ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * s) * a (n + 1) := by
  obtain ⟨M, hM⟩ := hb
  have ht : Summable (fun n : ℕ => a n * Real.cos (s * n) * ρ ^ n) := by
    apply ((summable_geometric_of_lt_one hp hl).mul_left M).of_norm_bounded
    intro n
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hp _),
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hM n))
      (pow_nonneg hp _)
  rw [hankelAbel, ht.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, Real.cos_zero, mul_one, pow_zero]
  rw [show ∀ a b : ℝ, 2 * (a + b) - a = a + 2 * b from fun a b => by ring]
  refine congrArg (fun u : ℝ => a 0 + 2 * u) (tsum_congr ?_)
  intro n
  rw [mul_comm s]
  ring

private def poissonFactor (w r : ℝ) : ℝ := (1 - r ^ 2) / ((1 - r) ^ 2 + w * r)

private theorem denom_pos {w r : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r) (hr' : r < 1) :
    0 < (1 - r) ^ 2 + w * r :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hr')) (mul_nonneg hw hr)

private theorem poissonFactor_order {u v r : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hr : 0 ≤ r) (hr' : r < 1) :
    0 ≤ poissonFactor u r ∧ poissonFactor v r ≤ poissonFactor u r ∧
      u * poissonFactor u r ≤ v * poissonFactor v r := by
  have hd := denom_pos hu hr hr'
  have hn : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr (pow_le_one₀ hr hr'.le)
  refine ⟨div_nonneg hn hd.le, div_le_div_of_nonneg_left hn hd
    (add_le_add_right (mul_le_mul_of_nonneg_right huv hr) _), ?_⟩
  unfold poissonFactor
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hd (denom_pos (hu.trans huv) hr hr')]
  exact sub_nonneg.mp (by
    convert mul_nonneg (mul_nonneg (sub_nonneg.mpr huv) hn) (sq_nonneg (1 - r)) using 1
    ring)

private theorem poissonFactor_series {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (s : ℝ) :
    2 * (∑' n : ℕ, r ^ n * Real.cos (s * n)) - 1 =
      poissonFactor (dispersion s) r := by
  let z := (r : ℂ) * Complex.exp (s * Complex.I)
  have hz : ‖z‖ = r := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsum : HasSum (fun n : ℕ => r ^ n * Real.cos (s * n)) (1 - z)⁻¹.re := by
    apply (Complex.hasSum_re (hasSum_geometric_of_norm_lt_one (hz.trans_lt hr'))).congr_fun
    intro n
    dsimp only [z]
    rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← Complex.exp_natCast_mul,
      ← mul_assoc, mul_comm (n : ℂ), ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  have hzre : z.re = r * Real.cos s := by
    dsimp only [z]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hd : Complex.normSq (1 - z) = (1 - r) ^ 2 + dispersion s * r := by
    rw [Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq, hz, one_mul,
      Complex.conj_re, hzre, dispersion]
    ring
  rw [hsum.tsum_eq, Complex.inv_re, hd, Complex.sub_re, Complex.one_re, hzre, poissonFactor]
  have hpos := denom_pos (dispersion_nonneg s) hr hr'
  rw [← mul_div_assoc, div_sub_one hpos.ne', div_left_inj₀ hpos.ne', dispersion]
  ring

private theorem damp_mem {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1) (x : Set.Icc (0 : ℝ) 1) :
    0 ≤ (x : ℝ) * ρ ∧ (x : ℝ) * ρ < 1 :=
  ⟨mul_nonneg x.property.1 hp, (mul_le_of_le_one_left hp x.property.2).trans_lt hl⟩

private theorem integrable_poissonFactor (μ : FiniteMeasure (Set.Icc (0 : ℝ) 1))
    {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1) {w : ℝ} (hw : 0 ≤ w) :
    Integrable (fun x : Set.Icc (0 : ℝ) 1 => poissonFactor w ((x : ℝ) * ρ)) μ.toMeasure := by
  apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
  have hc : Continuous (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ) * ρ) :=
    continuous_subtypeVal.mul continuous_const
  exact (continuous_const.sub (hc.pow 2)).div
    (((continuous_const.sub hc).pow 2).add (continuous_const.mul hc)) fun x =>
      (denom_pos hw (damp_mem hp hl x).1 (damp_mem hp hl x).2).ne'

private theorem hankelAbel_integral {a : ℕ → ℝ} (μ : FiniteMeasure (Set.Icc (0 : ℝ) 1))
    (hμ : ∀ n : ℕ, (∫ x, (x : ℝ) ^ n ∂μ.toMeasure) = a n)
    {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1) (s : ℝ) :
    hankelAbel a ρ s = ∫ x, poissonFactor (dispersion s) ((x : ℝ) * ρ) ∂μ.toMeasure := by
  let F (n : ℕ) (x : Set.Icc (0 : ℝ) 1) := (x : ℝ) ^ n * Real.cos (s * n) * ρ ^ n
  have hF (n : ℕ) : Integrable (F n) μ.toMeasure :=
    Continuous.integrable_of_hasCompactSupport
      (((continuous_subtypeVal.pow n).mul continuous_const).mul continuous_const) (.of_compactSpace _)
  have hb : Summable fun n => ∫ x, ‖F n x‖ ∂μ.toMeasure := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) ?_
      ((summable_geometric_of_lt_one hp hl).mul_left (μ.toMeasure.real Set.univ))
    intro n
    rw [← smul_eq_mul, ← integral_const]
    apply integral_mono (hF n).norm (integrable_const _)
    intro x
    dsimp only [F]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg x.property.1 _),
      Real.norm_of_nonneg (pow_nonneg hp _), Real.norm_eq_abs]
    apply mul_le_of_le_one_left (pow_nonneg hp n)
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ x.property.1 x.property.2)).trans
      (Real.abs_cos_le_one _)
  have h0 : (∫ _ : Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂μ.toMeasure) = a 0 := by
    simpa only [pow_zero] using hμ 0
  have heq (n : ℕ) : a n * Real.cos (s * n) * ρ ^ n = ∫ x, F n x ∂μ.toMeasure := by
    dsimp only [F]
    rw [integral_mul_const, integral_mul_const, hμ]
  unfold hankelAbel
  simp_rw [heq]
  rw [sub_eq_iff_eq_add, integral_tsum_of_summable_integral_norm hF hb,
    ← integral_const_mul, ← h0,
    ← integral_add (integrable_poissonFactor μ hp hl (dispersion_nonneg s)) (integrable_const _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hx := damp_mem hp hl x
  dsimp only
  rw [← poissonFactor_series hx.1 hx.2, sub_add_cancel]
  congr 1
  apply tsum_congr
  intro n
  dsimp only [F]
  rw [mul_pow]
  ring

/-- Comparison at arbitrary frequencies, ordered by the one-dimensional dispersion.
Hankel positivity supplies a moment measure on the unit interval. Abel damping keeps
the pointwise Poisson denominator positive even at zero frequency. -/
theorem hankelAbel_comparison {a : ℕ → ℝ} (hb : ∃ M : ℝ, ∀ n, |a n| ≤ M)
    (hh : HankelPositive a) {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1)
    {s t : ℝ} (hω : dispersion s ≤ dispersion t) :
    0 ≤ hankelAbel a ρ s ∧ hankelAbel a ρ t ≤ hankelAbel a ρ s ∧
      dispersion s * hankelAbel a ρ s ≤ dispersion t * hankelAbel a ρ t := by
  obtain ⟨μ, hμ⟩ := hh.exists_hausdorff_measure hb
  rw [hankelAbel_integral μ hμ hp hl s, hankelAbel_integral μ hμ hp hl t,
    ← integral_const_mul, ← integral_const_mul]
  have hs := integrable_poissonFactor μ hp hl (dispersion_nonneg s)
  have ht := integrable_poissonFactor μ hp hl (dispersion_nonneg t)
  have h (x : Set.Icc (0 : ℝ) 1) := poissonFactor_order (dispersion_nonneg s) hω
    (damp_mem hp hl x).1 (damp_mem hp hl x).2
  exact ⟨integral_nonneg (fun x => (h x).1), integral_mono ht hs (fun x => (h x).2.1),
    integral_mono (hs.const_mul _) (ht.const_mul _) (fun x => (h x).2.2)⟩

/-- On the fundamental half-period the Abel transform decreases and the transform
multiplied by the lattice dispersion increases. -/
theorem hankelAbel_order_on_Icc {a : ℕ → ℝ} (hb : ∃ M : ℝ, ∀ n, |a n| ≤ M)
    (hh : HankelPositive a) {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1) :
    (∀ s, 0 ≤ hankelAbel a ρ s) ∧ AntitoneOn (hankelAbel a ρ) (Set.Icc 0 Real.pi) ∧
      MonotoneOn (fun s => dispersion s * hankelAbel a ρ s) (Set.Icc 0 Real.pi) := by
  have h : MonotoneOn dispersion (Set.Icc 0 Real.pi) := by
    intro s hs t ht hst
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.antitoneOn_cos hs ht hst) 1)
      (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨fun s => (hankelAbel_comparison hb hh hp hl (le_refl (dispersion s))).1,
    fun _ hs _ ht hst => (hankelAbel_comparison hb hh hp hl (h hs ht hst)).2.1,
    fun _ hs _ ht hst => (hankelAbel_comparison hb hh hp hl (h hs ht hst)).2.2⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier
end
