module

public import UniqueCFT.Model.Report.Null.Read
public import UniqueCFT.Lattice.Report.Null.Expectation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pairing a localized reading with a uniformly bounded field test
may be evaluated by first conditioning the test on a finite table.
The error is smaller than any prescribed power of the box radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient)
open scoped Classical RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {K : Kernel P.menu.A} {R Δ B : ℝ}

theorem ambient_bound {u : Ambient μ} (hB : 0 ≤ B) (h : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ B) :
    ‖u‖ ≤ B := by
  have hn : ∀ᵐ X ∂μ.toMeasure, ‖u X‖ ≤ B := by simpa only [Real.norm_eq_abs] using h
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hB hn

theorem compare_pair
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (hL : Local K R) (hr : R < 1/2) (a : P.menu.A) (f : ↥(localized P.menu.A))
    (hB : 0 < B) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ S : Finset Site, box k ⊆ S → ∀ G : Ambient μ,
      (∀ᵐ X ∂μ.toMeasure, |G X| ≤ B) →
      (1+(k:ℝ))^d * |⟪(read hμ hcf hL hr a f).val,G⟫ -
        ∫ x, f.val x * Projection.mean μ K S x G ∂table μ hL| ≤ C := by
  let _ : Nonempty P.menu.A := ⟨a⟩
  let F := fun j => slice a j f
  obtain ⟨b,hs,hb⟩ := slice_bound a f
  have hf (j : ℕ) : Reads (box j) (F j) := slice_reads a j f
  obtain ⟨C,hC,hc⟩ := rapid_field_tail (readField_summable μ hL a hb hs) d
  let D := 41^d * ∑' j : ℕ, (1+(j:ℝ))^d * b j
  have hp (j) : 0 ≤ b j := (abs_nonneg _).trans (hb j (fun _ => a))
  have hD : 0 ≤ D := mul_nonneg (by positivity)
    (tsum_nonneg fun j => mul_nonneg (by positivity) (hp j))
  refine ⟨C*B+D*B,by positivity,fun k S hk G hG => ?_⟩
  let q := (1+(k:ℝ))^d
  have hq : 0 < q := by unfold q; positivity
  let u := ∑ j ∈ Finset.range (k/40), readField μ hL a (box j) (F j)
  let v := (read hμ hcf hL hr a f).val
  have h₁ : q * |⟪v,G⟫ - ⟪u,G⟫| ≤ C*B := by
    rw [←inner_sub_left]
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hq.le).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul (hc k) (ambient_bound hB.le hG) (norm_nonneg _) hC
  let g := fun x => Projection.mean μ K S x G
  have hg : Continuous g := (reads_mean μ K S G).continuous
  have hm := integrable_reading (table μ hL) (hg.mul (truncation_reads hf k).continuous)
  have hn := integrable_reading (table μ hL) ((localized_continuous f.property).mul hg)
  have h₂ : q * |⟪u,G⟫ - ∫ x, f.val x * g x ∂table μ hL| ≤ D*B := by
    have he : ⟪u,G⟫ = ∫ x, (g * truncation F k) x ∂table μ hL := partial_pair hL a hf hk G
    rw [he]
    change q * |(∫ x, (g * truncation F k) x ∂table μ hL) -
      ∫ x, (f.val * g) x ∂table μ hL| ≤ _
    rw [←integral_sub hm hn,←Real.norm_eq_abs,←le_div_iff₀' hq]
    refine (norm_integral_le_of_norm_le
      (integrable_const (μ := table μ hL) (D*B/q)) ?_).trans_eq (by simp)
    filter_upwards with x
    rw [Real.norm_eq_abs,Pi.mul_apply,Pi.mul_apply,mul_comm (g x),
      ←sub_mul,abs_mul,abs_sub_comm,le_div_iff₀' hq,←mul_assoc]
    have ht := rapid_tail hb hs d k x
    rw [(slice_sum a f x).tsum_eq] at ht
    exact mul_le_mul ht (mean_bound hL _ _ hG) (abs_nonneg _) hD
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ ⟪u,G⟫ _) hq.le).trans ?_
  rw [mul_add]
  exact add_le_add h₁ h₂

end UniqueCFT.Report.Null
end
