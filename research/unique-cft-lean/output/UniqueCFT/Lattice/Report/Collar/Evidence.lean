module

public import UniqueCFT.Lattice.Report.Collar.Contrast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two normalized nonnegative hypotheses with a common pinning record.
The number of patches enters through the square root. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : CriticalState) {A B P S T : Finset Site}
    {X Y G F H : SpinConfiguration → ℝ} {ε : ℝ}

variable {ι : Type*} {I : Finset ι} {L : ι → Finset Site} {e : ι → ℝ}
    {p : SpinConfiguration → ℝ} {η : ℝ}

private lemma compare_point {η d y p g : ℝ} (he : 0 < η) (hy : |y| ≤ 1)
    (hp : 0 ≤ p) (hg : 0 ≤ g) :
    2*η * |g * (d * (p*y))| ≤ g * (p * d^2) + η^2 * (g*p) := by
  have hd : 2 * η * |d| ≤ d^2 + η^2 := by
    linarith only [sq_nonneg (|d| - η), sq_abs d]
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hg]
  calc
    _ ≤ 2*η * (g * (|d| * (p*1))) := by gcongr
    _ = g * p * (2 * η * |d|) := by ring
    _ ≤ g * p * (d^2 + η^2) := mul_le_mul_of_nonneg_left hd (mul_nonneg hg hp)
    _ = _ := by ring

theorem contrast_test (lf : SpinLocal T F) (lg : SpinLocal T G) (hf : ∀ σ, |F σ| ≤ G σ)
    (lp : SpinLocal A p) (hp : ∀ σ, 0 ≤ p σ)
    (hzero : ∀ H, SpinLocal A H → (∫ σ, F σ * (p σ * H σ) ∂ν.val.toMeasure) = 0)
    (hnorm : (∫ σ, G σ * p σ ∂ν.val.toMeasure) = 2)
    (he : ∀ i ∈ I, 0 ≤ e i) (ho : ∀ i ∈ I, BoxOdds (L i) T (e i))
    (hη : 0 < η) (hcost : ∑ i ∈ I, (2 * e i)^2 ≤ η^2)
    (lh : SpinLocal (A ∪ I.biUnion L) H) (hh : ∀ σ, |H σ| ≤ 1) :
    |∫ σ, F σ * (p σ * H σ) ∂ν.val.toMeasure| ≤ 2*η := by
  let B := A ∪ I.biUnion L
  let D := contrast ν T B F G
  have ld : SpinLocal B D := contrast_local _ _ _ _ _
  have lp' : SpinLocal B p := lp.mono Finset.subset_union_left
  have ha := contrast_chain ν lf lg hf lp hp I L e he ho
  rw [contrast_energy_eq ν lf lg hf lp, hzero _ (contrast_local _ _ _ _ _),
    sub_zero, hnorm] at ha
  have hi := (lg.product (ld.mul (lp'.mul lh))).abs.integrable ν.val
  have hj := (lg.product (lp'.mul ld.square)).integrable ν.val
  have hk := (lg.product lp).integrable ν.val
  have hb (σ : SpinConfiguration) := compare_point hη (d := D σ) (hh σ) (hp σ)
    ((abs_nonneg _).trans (hf σ))
  have h := integral_mono (hi.const_mul (2*η)) (hj.add (hk.const_mul (η^2))) hb
  rw [integral_const_mul, integral_add' hj (hk.const_mul (η^2)), integral_const_mul, hnorm] at h
  rw [← contrast_pair ν lf lg hf (lp'.mul lh)]
  refine abs_integral_le_integral_abs.trans ?_
  apply (mul_le_mul_iff_right₀ (show 0 < 2*η by positivity)).mp
  change 2*η * (∫ σ, |G σ * (D σ * (p σ * H σ))| ∂ν.val.toMeasure) ≤ _
  change _ ≤ contrastEnergy ν T B F G p + _ at h
  linarith only [h, ha, hcost]

/-- The common weight p can be a complete hard pin, even if a remote
hypothesis vanishes on a nonempty portion of its support. -/
theorem compare_normalized (lx : SpinLocal T X) (ly : SpinLocal T Y)
    (hx : ∀ σ, 0 ≤ X σ) (hy : ∀ σ, 0 ≤ Y σ)
    (lp : SpinLocal A p) (hp : ∀ σ, 0 ≤ p σ)
    (hzero : ∀ H, SpinLocal A H →
      (∫ σ, X σ * (p σ * H σ) ∂ν.val.toMeasure) =
        ∫ σ, Y σ * (p σ * H σ) ∂ν.val.toMeasure)
    (hnorm : (∫ σ, X σ * p σ ∂ν.val.toMeasure) = 1)
    (he : ∀ i ∈ I, 0 ≤ e i) (ho : ∀ i ∈ I, BoxOdds (L i) T (e i))
    (hη : 0 < η) (hcost : ∑ i ∈ I, (2 * e i)^2 ≤ η^2)
    (lh : SpinLocal (A ∪ I.biUnion L) H) (hh : ∀ σ, |H σ| ≤ 1) :
    |(∫ σ, X σ * (p σ * H σ) ∂ν.val.toMeasure) -
      ∫ σ, Y σ * (p σ * H σ) ∂ν.val.toMeasure| ≤ 2*η := by
  have lg : SpinLocal T (fun σ => X σ + Y σ) :=
    fun σ τ h => congrArg₂ (· + ·) (lx σ τ h) (ly σ τ h)
  have hf (σ : SpinConfiguration) : |X σ - Y σ| ≤ X σ + Y σ := by
    simpa only [abs_of_nonneg (hx σ), abs_of_nonneg (hy σ)] using abs_sub (X σ) (Y σ)
  have h₁ (Z : SpinConfiguration → ℝ) (lz : SpinLocal A Z) :
      (∫ σ, (X σ - Y σ) * (p σ * Z σ) ∂ν.val.toMeasure) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub ((lx.product (lp.mul lz)).integrable ν.val)
      ((ly.product (lp.mul lz)).integrable ν.val), hzero _ lz, sub_self]
  have h₂ : (∫ σ, (X σ + Y σ) * p σ ∂ν.val.toMeasure) = 2 := by
    have hz := hzero (fun _ => 1) (fun _ _ _ => rfl)
    simp only [mul_one] at hz
    simp_rw [add_mul]
    rw [integral_add ((lx.product lp).integrable ν.val) ((ly.product lp).integrable ν.val),
      ← hz, hnorm]
    norm_num
  have h := contrast_test ν (lx.sub ly) lg hf lp hp h₁ h₂ he ho hη hcost lh hh
  simp_rw [sub_mul] at h
  rw [integral_sub ((lx.product (lp.product lh)).integrable ν.val)
    ((ly.product (lp.product lh)).integrable ν.val)] at h
  exact h

end UniqueCFT.Report.Collar
end
