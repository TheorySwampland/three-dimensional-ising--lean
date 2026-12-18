module

public import StressTensor.Unitarity.Finite.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Finite angular sums with strict energy cutoffs. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Unitarity

/-- The character with signed frequency k. -/
def wave (k : ℤ) (t : ℝ) := Complex.exp ((k : ℂ) * t * Complex.I)

@[simp] theorem wave_zero (t : ℝ) : wave 0 t = 1 := by simp [wave]

theorem wave_add (k l : ℤ) (t : ℝ) : wave (k + l) t = wave k t * wave l t := by
  simp only [wave, Int.cast_add, add_mul, Complex.exp_add]

def Frequencies (d : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ t : ℝ, f t = ∑ k ∈ band d, c k * wave k t

variable {d b : ℝ} {f g : ℝ → ℂ}

theorem frequencies_of_sum {ι : Type*} (s : Finset ι) (k : ι → ℤ) (c : ι → ℂ)
    (h : ∀ i ∈ s, |(k i : ℝ)| < d) :
    Frequencies d (fun t => ∑ i ∈ s, c i * wave (k i) t) := by
  refine ⟨fun j => ∑ i ∈ s, if j = k i then c i else 0, fun t => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := band d)]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [ite_mul, h i hi]

theorem Frequencies.add (hf : Frequencies d f) (hg : Frequencies d g) :
    Frequencies d (fun t => f t + g t) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨fun k => a k + b k, fun t => by simp only [ha, hb, add_mul, Finset.sum_add_distrib]⟩

theorem Frequencies.smul (hf : Frequencies d f) (r : ℂ) :
    Frequencies d (fun t => r * f t) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨fun k => r * a k, fun t => by simp only [ha, Finset.mul_sum, mul_assoc]⟩

theorem Frequencies.mono (hf : Frequencies d f) (h : d ≤ b) : Frequencies b f := by
  obtain ⟨a, ha⟩ := hf
  rw [funext ha]
  exact frequencies_of_sum (band d) id a (fun _ hi => (mem_band.mp hi).trans_le h)

theorem Frequencies.shift (hf : Frequencies d f) {k : ℤ} (hk : |(k : ℝ)| ≤ 1) :
    Frequencies (d + 1) (fun t => wave k t * f t) := by
  obtain ⟨a, ha⟩ := hf
  have hb (i) (hi : i ∈ band d) : |((i + k : ℤ) : ℝ)| < d + 1 := by
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (mem_band.mp hi) hk)
  convert frequencies_of_sum (band d) (fun i => i + k) a hb using 1
  funext t
  rw [ha, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [wave_add]; ring

theorem Frequencies.cos_mul (hf : Frequencies d f) :
    Frequencies (d + 1) (fun t => (Real.cos t : ℂ) * f t) := by
  have hp := hf.shift (k := 1) (by norm_num)
  have hn := hf.shift (k := -1) (by norm_num)
  convert (hp.add hn).smul (1 / 2) using 1
  funext t
  simp only [wave, Int.cast_one, Int.cast_neg, neg_one_mul, one_mul, Complex.exp_mul_I,
    Complex.sin_neg, Complex.cos_neg, Complex.ofReal_cos]
  ring

theorem Frequencies.sin_mul (hf : Frequencies d f) :
    Frequencies (d + 1) (fun t => (Real.sin t : ℂ) * f t) := by
  have hp := hf.shift (k := 1) (by norm_num)
  have hn := hf.shift (k := -1) (by norm_num)
  convert ((hp.smul (-1)).add hn).smul (Complex.I / 2) using 1
  funext t
  simp only [wave, Int.cast_one, Int.cast_neg, neg_one_mul, one_mul, Complex.exp_mul_I,
    Complex.sin_neg, Complex.cos_neg, Complex.ofReal_sin]
  linear_combination Complex.sin t * f t * Complex.I_sq

theorem frequencies_zero (d : ℝ) : Frequencies d (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => by simp⟩

end StressTensor.Separation
end
