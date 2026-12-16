module

public import UniqueCFT.Conformal.Radial.Resolved
import Mathlib.Tactic.Positivity

/-! Rapidly localized series of bounded magnetic readings, without a
choice of pointwise representatives on the exceptional null sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ)

def boundedSeries (μ : FieldLaw) : Submodule ℝ (ℕ → Ambient μ) where
  carrier := {f | (∀ i, f i ∈ localSpace μ (inside (packetRadius i))) ∧
    ∃ b : ℕ → ℝ, (∀ i, ∀ᵐ ω ∂μ.toMeasure, |f i ω| ≤ b i) ∧
      ∀ N : ℕ, Summable (fun i : ℕ => (1+(i:ℝ))^N * b i)}
  zero_mem' := by
    refine ⟨fun _ => Submodule.zero_mem _,fun _ => 0,fun _ => ?_,fun _ => by simp⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 μ.toMeasure] with ω hω
    change |(0 : Ambient μ) ω| ≤ 0
    rw [hω,Pi.zero_apply,abs_zero]
  add_mem' := by
    rintro f g ⟨hf,b,hb,hs⟩ ⟨hg,c,hc,ht⟩
    refine ⟨fun i => Submodule.add_mem _ (hf i) (hg i),fun i => b i + c i,fun i => ?_,?_⟩
    · filter_upwards [Lp.coeFn_add (f i) (g i),hb i,hc i] with ω he h₁ h₂
      change |(f i + g i) ω| ≤ _
      rw [he,Pi.add_apply]
      exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
    · intro N
      simpa only [mul_add] using (hs N).add (ht N)
  smul_mem' := by
    rintro t f ⟨hf,b,hb,hs⟩
    refine ⟨fun i => Submodule.smul_mem _ _ (hf i),fun i => |t| * b i,fun i => ?_,?_⟩
    · filter_upwards [Lp.coeFn_smul t (f i),hb i] with ω he h₁
      change |(t • f i) ω| ≤ _
      rw [he,Pi.smul_apply,smul_eq_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
    · intro N
      simpa only [mul_left_comm |t|] using (hs N).mul_left |t|

theorem bounded_rapid {f : ℕ → Ambient μ} (hf : f ∈ boundedSeries μ) : Rapid f := by
  obtain ⟨hu,b,hb,hs⟩ := hf
  refine ⟨hu,fun N => ?_⟩
  have h (i : ℕ) : ‖f i‖ ≤ b i := by
    have hn : 0 ≤ b i := (hb i).exists.elim fun _ h => (abs_nonneg _).trans h
    have h' : ∀ᵐ ω ∂μ.toMeasure, ‖f i ω‖ ≤ b i := by simpa only [Real.norm_eq_abs] using hb i
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hn h'
  have he : Summable (fun i : ℕ => (1+(i:ℝ))^N * ‖f i‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun i => mul_le_mul_of_nonneg_left (h i) (by positivity)) (hs N)
  simpa only [packetRadius,mul_pow,add_comm (1:ℝ),mul_assoc] using he.mul_left (10^N)

def sumSeries : boundedSeries μ →ₗ[ℝ] resolved hcf.1 where
  toFun f := ⟨∑' i, f.val i,resolved_sum hμ hcf (bounded_rapid f.property)⟩
  map_add' f g := Subtype.ext ((bounded_rapid f.property).sum.tsum_add
    (bounded_rapid g.property).sum)
  map_smul' c f := Subtype.ext ((bounded_rapid f.property).sum.tsum_const_smul c)

theorem sumSeries_apply (f : boundedSeries μ) :
    (sumSeries hμ hcf f).val = ∑' i, f.val i := rfl

end UniqueCFT.Radial
end
