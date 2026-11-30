module

public import NonzeroQFT.HankelSpectrumMonotone
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! Positive transverse Bernstein weights of a bounded space-time kernel. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped ComplexOrder

variable {X : Type*} [AddCommGroup X]

/-- The finite quadratic form of a translation-invariant spatial kernel. -/
def spatialQuadraticForm {ι : Type} [Fintype ι] (F : X → ℂ) (x : ι → X) (c : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, star (c i) * c j * F (x i - x j)

/-- Reflection positivity in the time coordinate and stationary shifts in the
transverse coordinate. -/
def SpaceTimeHankelPositive (K : ℝ → X → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (s : ι → ℝ), (∀ i, 0 ≤ s i) →
    ∀ (x : ι → X) (c : ι → ℂ) (t : ℝ), 0 ≤ t →
      0 ≤ ∑ i, ∑ j, star (c i) * c j * K (t + s i + s j) (x i - x j)

/-- The forward Hausdorff difference of a complex sequence. -/
def packetDiff (a : ℕ → ℂ) (n : ℕ) : ℂ := a n - a (n + 1)

private theorem packetDiff_re (a : ℕ → ℂ) (r n : ℕ) :
    ((packetDiff^[r]) a n).re = (hankelDiff^[r]) (fun k => (a k).re) n := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply', packetDiff, hankelDiff, Complex.sub_re, ih]

private theorem packetDiff_im (a : ℕ → ℂ) (ha : ∀ n, (a n).im = 0) (r n : ℕ) :
    ((packetDiff^[r]) a n).im = 0 := by
  induction r generalizing n with
  | zero => exact ha n
  | succ r ih =>
    simp only [Function.iterate_succ_apply', packetDiff, Complex.sub_im, ih, sub_self]

private theorem spatialQuadraticForm_packetDiff {ι : Type} [Fintype ι]
    (A : ℕ → X → ℂ) (x : ι → X) (c : ι → ℂ) (r n : ℕ) :
    spatialQuadraticForm (fun y => (packetDiff^[r]) (fun k => A k y) n) x c =
      (packetDiff^[r]) (fun k => spatialQuadraticForm (A k) x c) n := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply', packetDiff]
    rw [← ih n, ← ih (n + 1)]
    simp only [spatialQuadraticForm, mul_sub, Finset.sum_sub_distrib]

/-- The scalar sequence of any fixed transverse quadratic form inherits the full
delayed Hankel positivity in its time variable. -/
theorem SpaceTimeHankelPositive.hankelSpatialQuadraticForm {K : ℝ → X → ℂ}
    (hK : SpaceTimeHankelPositive K) {h : ℝ} (hh : 0 ≤ h)
    {ι : Type} [Fintype ι] (x : ι → X) (c : ι → ℂ) :
    HankelPositive (fun n => (spatialQuadraticForm (K ((n : ℝ) * h)) x c).re) := by
  intro κ _ d e n
  have hp := hK (κ × ι) (fun p => (d p.1 : ℝ) * h)
    (fun p => mul_nonneg (Nat.cast_nonneg _) hh) (fun p => x p.2)
    (fun p => (e p.1 : ℂ) * c p.2) ((n : ℝ) * h) (mul_nonneg (Nat.cast_nonneg _) hh)
  have hsum :
      ∑ p : κ × ι, ∑ q : κ × ι, star ((e p.1 : ℂ) * c p.2) * ((e q.1 : ℂ) * c q.2) *
        K ((n : ℝ) * h + (d p.1 : ℝ) * h + (d q.1 : ℝ) * h) (x p.2 - x q.2) =
      ∑ i, ∑ j, ((e i * e j : ℝ) : ℂ) *
        spatialQuadraticForm (K (((n + d i + d j : ℕ) : ℝ) * h)) x c := by
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [spatialQuadraticForm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    have he : (n : ℝ) * h + (d i : ℝ) * h + (d j : ℝ) * h =
        ((n + d i + d j : ℕ) : ℝ) * h := by push_cast; ring
    rw [he, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hsum] at hp
  have hRe : 0 ≤ Complex.reCLM (∑ i, ∑ j, ((e i * e j : ℝ) : ℂ) *
      spatialQuadraticForm (K (((n + d i + d j : ℕ) : ℝ) * h)) x c) := hp.1
  simpa only [map_sum, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using hRe

/-- A Bernstein grid weight for the sampled kernel, as a function of transverse shift. -/
noncomputable def spectralPacketBernsteinWeight (K : ℝ → X → ℂ) (h : ℝ)
    (N j : ℕ) (x : X) : ℂ :=
  (N.choose j : ℂ) * (packetDiff^[N - j]) (fun n => K ((n : ℝ) * h) x) j

/-- Each Bernstein grid weight is positive definite in the transverse coordinate. -/
theorem SpaceTimeHankelPositive.bernsteinWeight_positive {K : ℝ → X → ℂ}
    (hK : SpaceTimeHankelPositive K) (hB : ∃ B : ℝ, ∀ t, 0 ≤ t → ∀ x, ‖K t x‖ ≤ B)
    {h : ℝ} (hh : 0 ≤ h) (N j : ℕ) {ι : Type} [Fintype ι] (x : ι → X) (c : ι → ℂ) :
    0 ≤ spatialQuadraticForm (spectralPacketBernsteinWeight K h N j) x c := by
  let A (n : ℕ) := spatialQuadraticForm (K ((n : ℝ) * h)) x c
  have hA (n : ℕ) : 0 ≤ A n := by
    simpa [A, spatialQuadraticForm] using hK ι (fun _ => 0) (fun _ => le_rfl) x c
      ((n : ℝ) * h) (mul_nonneg (Nat.cast_nonneg _) hh)
  obtain ⟨B, hB⟩ := hB
  have hBound : ∃ C : ℝ, ∀ n, |(A n).re| ≤ C := by
    refine ⟨∑ i, ∑ k, ‖c i‖ * ‖c k‖ * B, fun n => ?_⟩
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold A spatialQuadraticForm
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    simp only [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (hB _ (mul_nonneg (Nat.cast_nonneg _) hh) _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hAherm : ∀ n, (A n).im = 0 := fun n => (hA n).2.symm
  have hAn : 0 ≤ ((packetDiff^[N - j]) A j).re := by
    rw [packetDiff_re]
    exact (hK.hankelSpatialQuadraticForm hh x c).completeMonotone hBound (N - j) j
  have hAim := packetDiff_im A hAherm (N - j) j
  have hWeight : spatialQuadraticForm (spectralPacketBernsteinWeight K h N j) x c =
      (N.choose j : ℂ) * (packetDiff^[N - j]) A j := by
    rw [← spatialQuadraticForm_packetDiff]
    simp only [spectralPacketBernsteinWeight, spatialQuadraticForm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hWeight]
  rw [Complex.nonneg_iff, Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    hAim]
  simpa only [mul_zero, zero_mul, sub_zero, add_zero, and_true] using
    mul_nonneg (Nat.cast_nonneg (N.choose j)) hAn

omit [AddCommGroup X] in
/-- Continuity of all transverse time slices passes to every Bernstein weight. -/
theorem continuous_spectralPacketBernsteinWeight [TopologicalSpace X] {K : ℝ → X → ℂ}
    (hK : ∀ t, Continuous (K t)) (h : ℝ) (N j : ℕ) :
    Continuous (spectralPacketBernsteinWeight K h N j) := by
  have hc (r n : ℕ) : Continuous fun x => (packetDiff^[r]) (fun k => K ((k : ℝ) * h) x) n := by
    induction r generalizing n with
    | zero => exact hK _
    | succ r ih =>
      simp only [Function.iterate_succ_apply', packetDiff]
      exact continuous_sub.comp ((ih n).prodMk (ih (n + 1)))
  exact continuous_const.mul (hc _ _)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
