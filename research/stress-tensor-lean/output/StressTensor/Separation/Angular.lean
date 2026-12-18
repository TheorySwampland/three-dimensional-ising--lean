module

public import StressTensor.Separation.Frequency
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Algebraic extraction of an angular mode. Only finite trigonometric sums
are used. The projection is never interchanged with a limiting process. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Unitarity

private def character (k : ℤ) : Multiplicative ℝ →* ℂ where
  toFun x := wave k x.toAdd
  map_one' := by simp [wave]
  map_mul' x y := by
    change wave k (x.toAdd + y.toAdd) = _
    simp only [wave, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

theorem wave_injective : Function.Injective wave := by
  intro k l h
  by_contra hne
  have hn : (k : ℂ) - l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  let t := Real.pi / ((k : ℝ) - l)
  have he : wave (k - l) t = 1 := by
    apply mul_right_cancel₀ (show wave l t ≠ 0 from Complex.exp_ne_zero _)
    rw [← wave_add, sub_add_cancel, h, one_mul]
  have hp : wave (k - l) t = -1 := by
    rw [wave, Int.cast_sub, show (t : ℂ) = Real.pi / ((k : ℂ) - l) by simp [t],
      mul_div_cancel₀ _ hn, Complex.exp_pi_mul_I]
  exact (by norm_num : (-1 : ℂ) ≠ 1) (hp.symm.trans he)

theorem wave_linearIndependent : LinearIndependent ℂ wave := by
  have hi : Function.Injective character := by
    intro k l h
    exact wave_injective (funext fun t => DFunLike.congr_fun h (Multiplicative.ofAdd t))
  exact (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp character hi

/-- The k-th Laurent coefficient on the span of the circle characters.
Outside this span its particular extension is immaterial. -/
def extract (k : ℤ) : (ℝ → ℂ) →ₗ[ℂ] ℂ :=
  (Finsupp.lapply k).comp (Finsupp.linearCombination ℂ wave).leftInverse

@[simp] theorem extract_wave (k j : ℤ) : extract k (wave j) = if j = k then 1 else 0 := by
  have hh : LinearMap.ker (Finsupp.linearCombination ℂ wave) = ⊥ :=
    LinearMap.ker_eq_bot.mpr wave_linearIndependent
  have hj := LinearMap.leftInverse_apply_of_inj hh (Finsupp.single j 1)
  rw [Finsupp.linearCombination_single, one_smul] at hj
  simp only [extract, LinearMap.comp_apply, hj, Finsupp.lapply_apply, Finsupp.single_apply]

theorem extract_const_mul (k : ℤ) (a : ℂ) (f : ℝ → ℂ) :
    extract k (fun t => a * f t) = a * extract k f :=
  (extract k).map_smul a f

theorem extract_mul_const (k : ℤ) (a : ℂ) (f : ℝ → ℂ) :
    extract k (fun t => f t * a) = extract k f * a := by
  simpa only [mul_comm a] using extract_const_mul k a f

theorem extract_sum {ι : Type*} (k : ℤ) (s : Finset ι) (f : ι → ℝ → ℂ) :
    extract k (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, extract k (f i) := by
  rw [← map_sum]
  exact congrArg (extract k) (by funext; simp)

theorem Frequencies.extract_zero {d : ℝ} {f : ℝ → ℂ} (hf : Frequencies d f)
    {j : ℤ} (hj : d ≤ |(j : ℝ)|) : extract j f = 0 := by
  obtain ⟨a,ha⟩ := hf
  rw [funext ha, extract_sum j (band d) (fun i t => a i * wave i t)]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hne : i ≠ j := fun h => hj.not_gt (h ▸ mem_band.mp hi)
  rw [extract_const_mul, extract_wave, ite_eq_right hne, mul_zero]

/-- A product of strict frequencies and a Taylor term of degree n
cannot reach the highest frequency of total radial degree d+n. -/
theorem Frequencies.extract_product {d : ℝ} {f g : ℝ → ℂ}
    (hf : Frequencies d f) (n : ℕ) (hg : Frequencies (n + 1) g)
    {j : ℤ} (hj : d + n ≤ |(j : ℝ)|) : extract j (fun t => f t * g t) = 0 := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  simp_rw [ha, hb, Finset.sum_mul, Finset.mul_sum]
  rw [extract_sum j _ (fun k t => ∑ l ∈ band (n+1), (a k * wave k t) * (b l * wave l t))]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [extract_sum j _ (fun l t => (a k * wave k t) * (b l * wave l t))]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hl' : |(l : ℝ)| ≤ n := by
    have h : |l| < (n : ℤ) + 1 := by exact_mod_cast mem_band.mp hl
    exact_mod_cast (show |l| ≤ (n : ℤ) by omega)
  have hne : k + l ≠ j := by
    rintro rfl
    rw [Int.cast_add] at hj
    exact hj.not_gt ((abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (mem_band.mp hk) hl'))
  simp_rw [mul_mul_mul_comm (a k) _ (b l), ← wave_add]
  rw [extract_const_mul, extract_wave, ite_eq_right hne, mul_zero]

end StressTensor.Separation
end
