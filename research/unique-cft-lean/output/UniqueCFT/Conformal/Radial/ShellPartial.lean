module

public import UniqueCFT.Conformal.Radial.ShellSum
public import UniqueCFT.Conformal.Radial.ShellSmooth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Truncating a rapidly localized expansion just before a sphere
changes the predicted norm by the bounded tail. After a second radial
step, the entire truncated part admits a uniform pointwise bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {Δ : ℝ} (hcf : IsConformalField μ Δ)

include hμ in
theorem shell_partial (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℕ → Ambient μ} {r : ℕ → ℝ},
      (∀ i, 1 ≤ r i) → (∀ i, f i ∈ localSpace μ (inside (r i))) →
      Summable (fun i => r i ^ N * ‖f i‖) →
      (∀ d : ℝ, 0 ≤ d → d ≤ (N:ℝ) → HasCoordinate hcf.1 d (∑' i, f i) 0) →
      ∀ (k : ℕ) (R : ℝ), 0 < R → (∀ i < k, r i ≤ R) → (∀ i, k ≤ i → R ≤ r i) →
      ∀ᵐ ω ∂μ.toMeasure,
        |((sphereAt μ 0 (2*R)).starProjection (∑ i ∈ Finset.range k, f i)) ω| ≤
          (R^N)⁻¹ * (C * (∑' i, r i^N * ‖f i‖)) := by
  obtain ⟨B,hB,hb⟩ := shell_sum hμ hcf N
  obtain ⟨D,hD,hd⟩ := shell_smooth hμ hcf
  refine ⟨D*(B+1),by positivity,fun {f} {r} hr hf ha hz k R hR hlo hhi => ?_⟩
  let y := ∑ i ∈ Finset.range k, f i
  have hy : y ∈ localSpace μ (inside R) := by
    refine Submodule.sum_mem _ fun i hi => localSpace_mono μ ?_ (hf i)
    exact fun _ h => lt_of_lt_of_le h (hlo i (Finset.mem_range.mp hi))
  have hsum : y = (∑' i, f i) - (∑' i, f (i+k)) :=
    eq_sub_iff_add_eq.mpr ((base_summable hr ha).sum_add_tsum_nat_add k)
  have hnorm := (shell_le hcf.1 R _).trans (shell_tail hR hr ha hhi)
  filter_upwards [hd R hR y hy] with ω hω
  refine hω.trans ?_
  rw [hsum,map_sub]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (hb hr hf ha hz R hR) hnorm)) hD.le) ?_
  exact le_of_eq (by ring)

end UniqueCFT.Radial
end
