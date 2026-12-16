module

public import UniqueCFT.Entropy.WordRowIntegral
public import UniqueCFT.Entropy.Purification.Rescale
import Mathlib.Basic.Real.Pointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacing the marginal reference by a uniform matrix reference

Scaling each row by its own marginal weight times the matrix dimension
puts all reference penalties on the same scale. Rows of weight zero
give zero variational gain. The integral differs by the marginal
entropy defect from the uniform state.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

open Set MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {n : ℕ} {Ω : H} {t : ℝ} (e : Chart F n)

def uniformObjective (Ω : H) (i : Fin n) (t : ℝ) (X : H →L[ℂ] H) : ℝ :=
  2 * (inner ℂ (e.unit i i Ω) (X Ω)).re -
    (t * ‖X Ω‖ ^ 2 + (n : ℝ)⁻¹ * ∑ j, ‖star X (e.unit i j Ω)‖ ^ 2)

def uniformRow (Ω : H) (P : VonNeumannAlgebra H) (i : Fin n) (t : ℝ) :=
  ⨆ X : ↥(join F P), e.uniformObjective Ω i t X.val

def uniformGap (Ω : H) (P : VonNeumannAlgebra H) (i : Fin n) (t : ℝ) :=
  e.uniformRow Ω P i t - e.spectrum.weights Ω i / (1+t)

theorem uniformObjective_upper (i : Fin n) (ht : 0 < t) (X : H →L[ℂ] H) :
    e.uniformObjective Ω i t X ≤ ‖e.unit i i Ω‖ ^ 2 / t := by
  have hn : 0 ≤ (n : ℝ)⁻¹ * ∑ j, ‖star X (e.unit i j Ω)‖ ^ 2 := by positivity
  have hi := (Complex.re_le_norm (inner ℂ (e.unit i i Ω) (X Ω))).trans
    (norm_inner_le_norm _ _)
  unfold uniformObjective
  rw [le_div_iff₀ ht]
  nlinarith only [sq_nonneg (‖e.unit i i Ω‖ - t * ‖X Ω‖), mul_nonneg ht.le hn,
    mul_le_mul_of_nonneg_left hi ht.le]

theorem uniformObjective_le (i : Fin n) (ht : 0 < t) {X : H →L[ℂ] H}
    (hx : X ∈ join F P) : e.uniformObjective Ω i t X ≤ e.uniformRow Ω P i t := by
  unfold uniformRow
  refine le_ciSup (f := fun Y : ↥(join F P) => e.uniformObjective Ω i t Y.val) ?_ (⟨X, hx⟩ : ↥(join F P))
  exact ⟨_, Set.forall_mem_range.mpr fun Y => e.uniformObjective_upper i ht Y.val⟩

theorem uniformRow_zero (P : VonNeumannAlgebra H) (i : Fin n)
    (hi : e.spectrum.weights Ω i = 0) (ht : 0 < t) :
    e.uniformRow Ω P i t = 0 := by
  apply le_antisymm
  · apply ciSup_le
    intro X
    exact (e.uniformObjective_upper i ht X.val).trans_eq (by rw [e.norm_unit_sq, hi, zero_div])
  · simpa [uniformObjective] using e.uniformObjective_le (Ω := Ω) (P := P) i ht
      (zero_mem (join F P))

theorem uniformObjective_scaled (Ω : H) (i : Fin n) (t : ℝ) (X : H →L[ℂ] H) :
    let q := e.spectrum.weights Ω i * n
    e.uniformObjective Ω i t ((q : ℂ) • X) = q * e.rowObjective Ω i (q * t) X := by
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr i.pos).ne'
  simp only [uniformObjective, rowObjective, star_smul, Complex.star_def, Complex.conj_ofReal,
    smul_apply, inner_smul_right, Complex.re_ofReal_mul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  field_simp

theorem uniformRow_scaled (Ω : H) (P : VonNeumannAlgebra H) (i : Fin n) (ht : 0 < t) :
    let q := e.spectrum.weights Ω i * n
    e.uniformRow Ω P i t = q * e.rowResolvent Ω P i (q * t) := by
  let q := e.spectrum.weights Ω i * n
  have hp : 0 ≤ e.spectrum.weights Ω i := (e.ray i).weight_nonneg Ω
  rcases hp.eq_or_lt with he | hp
  · simp only [he.symm, zero_mul, e.uniformRow_zero P i he.symm ht]
  have hq : 0 < q := mul_pos hp (Nat.cast_pos.mpr i.pos)
  let D := join F P
  let scale (X : ↥D) : ↥D :=
    ⟨(q:ℂ) • X.val, D.toStarSubalgebra.smul_mem X.property _⟩
  have hs : Function.Surjective scale := by
    intro Y
    exact ⟨⟨(q:ℂ)⁻¹ • Y.val, D.toStarSubalgebra.smul_mem Y.property _⟩,
      Subtype.ext (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hq.ne') Y.val)⟩
  change (⨆ X : ↥D, e.uniformObjective Ω i t X.val) = q * e.rowResolvent Ω P i (q*t)
  rw [← hs.iSup_comp (fun X : ↥D => e.uniformObjective Ω i t X.val),
    rowResolvent, Real.mul_iSup_of_nonneg hq.le]
  exact iSup_congr fun X => e.uniformObjective_scaled Ω i t X.val

theorem uniform_row_integral (hΩ : ‖Ω‖ = 1) (P : VonNeumannAlgebra H) (i : Fin n) :
    IntegrableOn (e.uniformGap Ω P i) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), e.uniformGap Ω P i t) =
        (∫ t in Ioi (0 : ℝ), e.rowGap Ω P i t) +
        e.spectrum.weights Ω i * (Real.log (e.spectrum.weights Ω i) + Real.log n) := by
  let p := e.spectrum.weights Ω i
  let q := p * n
  have hp : 0 ≤ p := (e.ray i).weight_nonneg Ω
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr i.pos
  have hz (he : q = 0) : p = 0 := (mul_eq_zero.mp he).resolve_right hn.ne'
  have hi := row_rescale (p := p) (q := q) (G := e.uniformRow Ω P i) (mul_nonneg hp hn.le)
    (e.rowGap_integrable hΩ P i)
    (fun he => ⟨hz he, fun _ ht => e.rowGap_zero hΩ P i (hz he) ht⟩)
    (fun t ht => by rw [e.uniformRow_scaled Ω P i ht, rowGap, sub_add_cancel])
  refine ⟨hi.1, hi.2.trans ?_⟩
  rcases hp.eq_or_lt with hp | hp
  · simp only [show e.spectrum.weights Ω i = p from rfl, ← hp, zero_mul]
  rw [show Real.log q = Real.log p + Real.log n from Real.log_mul hp.ne' hn.ne']

theorem uniform_information (hΩ : ‖Ω‖ = 1) (_hn : n ≠ 0)
    (hd : e.spectrum.Diagonal Ω) (hfp : Apart F P) :
    IntegrableOn (fun t => ∑ i, e.uniformGap Ω P i t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), ∑ i, e.uniformGap Ω P i t) =
        mutualInfo Ω F P - factorEntropy Ω F + Real.log n := by
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := (e.uniform_row_integral hΩ P i).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, e.mutual_eq_row_sum hΩ hd hfp, hd.factor_eq, Spectrum.entropy]
  simp only [fun i => (e.uniform_row_integral hΩ P i).2, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, e.spectrum.sum_weights hΩ, one_mul, sub_neg_eq_add, add_assoc]

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
