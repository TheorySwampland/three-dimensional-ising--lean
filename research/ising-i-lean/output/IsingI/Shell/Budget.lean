module

public import IsingI.Barrier.Basic
import IsingI.Barrier.Response
import IsingI.Magnetic.Derivative
import IsingI.Wall.Pressure
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Magnetic probes at separated scales

Each normalized probe has mass at most the reciprocal of its amplitude
and zero-field response at most a constant times its amplitude. When the
amplitude halves, the combined mass of all earlier probes can pay for
both cross terms with the next one.
-/

@[expose] public section
noncomputable section
namespace IsingI.Shell

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open Barrier

variable {V : Type*} [Fintype V]

/-- Zero-field response to an applied field. -/
def row (J : V → V → ℝ) (f : V → ℝ) (i : V) : ℝ :=
  ∑ j, f j * correlation J 0 i j

/-- The linear response bounds magnetization at every positive field. -/
theorem mean_le_row {J : V → V → ℝ} (hJ : ∀ i j, 0 ≤ J i j)
    {f : V → ℝ} (hf : 0 ≤ f) (i : V) : mean J f i ≤ row J f i := by
  let F (t : ℝ) := mean J (t • f) i
  let G (t : ℝ) := ∑ j, f j * (correlation J (t • f) i j -
    mean J (t • f) i * mean J (t • f) j)
  have hd : ∀ t, HasDerivAt F (G t) t := Magnetic.hasDerivAt_mean J f i
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t, _, he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one hc.continuousOn
    (fun t _ => hd t)
  simp only [F, one_smul, zero_smul, mean_zero, sub_zero, div_one] at he
  rw [← he]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (covariance_le_zero_field J hJ _ i j) (hf j)

variable {J : V → V → ℝ} {f g H : V → ℝ} {A ε q q' q₀ C : ℝ}
  {B : Set V} {n : ℕ}

theorem pair_eq_row (J : V → V → ℝ) (f g : V → ℝ) :
    pair J f g = ∑ i, f i * row J g i := by
  simp only [pair, row, Finset.mul_sum, mul_assoc]

theorem pair_le_of_row (hf : 0 ≤ f) (hA : 0 ≤ A) (hm : (∑ i, f i) * q ≤ 1)
    (hr : ∀ i, row J g i ≤ A * q) : pair J f g ≤ A := by
  calc
    _ = ∑ i, f i * row J g i := pair_eq_row _ _ _
    _ ≤ ∑ i, f i * (A * q) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hr i) (hf i)
    _ = A * ((∑ i, f i) * q) := by rw [← Finset.sum_mul]; ring
    _ ≤ A := mul_le_of_le_one_right hA hm

/-- A field testing a shell on which the magnetization is too large.
The excluded set is the cube inside the separator. -/
structure Probe (J : V → V → ℝ) (H : V → ℝ) (B : Set V) (A ε q : ℝ)
    (g : V → ℝ) : Prop where
  nonneg : 0 ≤ g
  vanish : ∀ i ∈ B, g i = 0
  mass : (∑ i, g i) * q ≤ 1
  response : ∀ i, row J g i ≤ A * q
  gain : ε ≤ ∑ i, g i * mean J H i

/-- In the accumulated field, the newest amplitude is q and the original
amplitude is q₀. The response estimate leaves room for later shells. -/
structure Budget (J : V → V → ℝ) (H : V → ℝ) (B : Set V) (A ε q₀ q : ℝ)
    (n : ℕ) (f : V → ℝ) : Prop where
  nonneg : 0 ≤ f
  vanish : ∀ i ∈ B, f i = 0
  mass : (∑ i, f i) * q ≤ 2
  response : ∀ i, row J f i + A * q ≤ A * q₀
  energy : pair J f f ≤ 3 * A * n
  gain : (n : ℝ) * ε ≤ ∑ i, f i * mean J H i

theorem Budget.zero (J : V → V → ℝ) (H : V → ℝ) (B : Set V) (A ε q : ℝ) :
    Budget J H B A ε q q 0 0 := by
  constructor <;> simp [pair, row]

theorem Budget.add (h : Budget J H B A ε q₀ q n f) (hA : 0 ≤ A)
    (hhalf : 2 * q' ≤ q) (hg : Probe J H B A ε q' g) :
    Budget J H B A ε q₀ q' (n+1) (f+g) := by
  have hm : (∑ i, f i) * q' ≤ 1 := by
    have hs : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => h.nonneg i
    linarith only [h.mass, mul_le_mul_of_nonneg_left hhalf hs]
  refine ⟨add_nonneg h.nonneg hg.nonneg, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [Pi.add_apply, h.vanish i hi, hg.vanish i hi, add_zero]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, add_mul]
    linarith only [hm, hg.mass]
  · intro i
    have hr : row J (f+g) i = row J f i + row J g i := by
      simp only [row, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hr]
    linarith only [h.response i, hg.response i, mul_le_mul_of_nonneg_left hhalf hA]
  · rw [pair_add_left, pair_add_right, pair_add_right, pair_comm J g f, Nat.cast_add,
      Nat.cast_one]
    linarith only [h.energy, pair_le_of_row h.nonneg hA hm hg.response,
      pair_le_of_row hg.nonneg hA hg.mass hg.response]
  · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Nat.cast_add,
      Nat.cast_one, one_mul]
    exact add_le_add h.gain hg.gain

/-- A uniformly small fraction of the testing field keeps the separator
magnetization under control. -/
theorem Budget.mean_le (h : Budget J H B A ε q₀ q n f)
    (hJ : ∀ i j, 0 ≤ J i j) (hA : 0 ≤ A) (hq : 0 ≤ q) (hq₀ : 0 ≤ q₀)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (i : V) :
    mean J (H + a • f) i ≤ mean J H i + 2 * A * q₀ := by
  have hf : 0 ≤ a • f := fun j => mul_nonneg ha (h.nonneg j)
  have hr : row J (a • f) i = a * row J f i := by
    simp only [row, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hrow : row J f i ≤ A * q₀ := by
    linarith only [h.response i, mul_nonneg hA hq]
  have hm : mean J (a • f) i ≤ A * q₀ := by
    refine (mean_le_row hJ hf i).trans ?_
    rw [hr]
    exact (mul_le_mul_of_nonneg_left hrow ha).trans
      (mul_le_of_le_one_left (mul_nonneg hA hq₀) ha')
  exact (Wall.mean_add_le hJ H hf i).trans (by linarith only [hm])

/-- The tangent-plane lower bound grows linearly in the number of
unsuccessful probes after the common amplitude is made small. -/
theorem Budget.cross_lower (h : Budget J H B A ε q₀ q n f) (hJ : ∀ i j, 0 ≤ J i j)
    {a : ℝ} (ha : 0 ≤ a) (hsmall : 6 * A * a ≤ ε) :
    (n : ℝ) * (a * ε / 2) ≤ P J (H + a • f) - P J H - P J (a • f) := by
  have hf : 0 ≤ a • f := fun j => mul_nonneg ha (h.nonneg j)
  have hlow : a * (n * ε) ≤ ∑ i, (a • f) i * mean J H i := by
    simpa only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] using
      mul_le_mul_of_nonneg_left h.gain ha
  have hhigh : (∑ i, (a • f) i * mean J (a • f) i) ≤ a^2 * (3*A*n) := by
    calc
      _ ≤ ∑ i, (a • f) i * row J (a • f) i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mean_le_row hJ hf i) (hf i)
      _ = a^2 * pair J f f := by
        rw [← pair_eq_row, pair_smul_left, pair_smul_right, sq, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left h.energy (sq_nonneg _)
  refine le_trans ?_ (Wall.cross_lower J H (a • f))
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith only [hlow, hhigh, mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ (n : ℝ) * a by positivity)]

end IsingI.Shell
end
