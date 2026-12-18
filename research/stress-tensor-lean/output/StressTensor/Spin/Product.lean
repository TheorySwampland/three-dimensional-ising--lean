module

public import StressTensor.Spin.Product.Bound
public import StressTensor.Spin.Product.Scale
public import StressTensor.Spin.Shift

/-! Equicontinuity at all separated physical tuples. The proof takes one
positive physical radius below the minimum gap and replaces one slot at
a time. No parity restriction or distinct-coordinate hypothesis is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Spin

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance
open UniqueCFT.Report.Response (arm)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor} {Δ : ℝ}
    {m : ℕ} {x : Config 2 m} {a : ℕ → ℝ} {u v : ℕ → Fin m → Site}

/-- Equicontinuity for a change in a single magnetic insertion.
At the comparison scale R the product (z arm(R))^m stays bounded. -/
theorem moving_slot (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (hc : IsNormalizedConformalField μ Δ) (hx : Function.Injective x) (ha : IsVanishingMesh a)
    (hu : ∀ i, Tendsto (fun j => latticePoint (a j) (u j i)) atTop (𝓝 (x i)))
    (i : Fin m) (hv : Tendsto (fun j => latticePoint (a j) (v j i)) atTop (𝓝 (x i)))
    (huv : ∀ j l, l ≠ i → u j l = v j l) :
    Tendsto (fun j => (z (a j) : ℝ) ^ m * ((∫ σ, ∏ l, spinValue σ (u j l) ∂ν.val.toMeasure) -
      (∫ σ, ∏ l, spinValue σ (v j l) ∂ν.val.toMeasure))) atTop (𝓝 0) := by
  obtain ⟨b, C, ζ, hb, hC, hζ, hshift⟩ := shift ν
  obtain ⟨d, K, hd, _, hK⟩ := predicted_bound ν
  obtain ⟨s, hs, hg⟩ := physical_margin hx
  let r (j : ℕ) := latticeRadius (v j i - u j i) + 1
  let R (j : ℕ) := ⌊s / a j⌋₊
  obtain ⟨hsmall, hroom⟩ := vanishing_displacement ha hs (u := fun j => u j i)
    (v := fun j => v j i) (hu i) hv
  have hbound := (((hsmall.rpow_const (p := ζ) (Or.inr hζ.le)).const_mul C).mul
    ((normalized_arm hl hn hc ha hs).pow m)).mul_const (K ^ (m - 1))
  rw [Real.zero_rpow hζ.ne', mul_zero, zero_mul, zero_mul] at hbound
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hbound)
  filter_upwards [hroom b, hroom d, discrete_margin ha hs hg hu] with j h₁ h₂ hsep
  have hrj : 0 < r j := Nat.succ_pos _
  have hdr : d ≤ R j := (Nat.le_mul_of_pos_right d hrj).trans h₂
  have hrR : r j ≤ R j := (Nat.le_mul_of_pos_left (r j) hb).trans h₁
  have hmove : latticeRadius (v j i - u j i) ≤ r j := Nat.le_succ _
  exact slot_bound (hd.trans_le hdr) (c := C * ((r j : ℝ) / R j) ^ ζ)
    (by positivity) (hK _ hdr) i (u j) (v j) (huv j) hsep (hmove.trans hrR)
    (hshift _ _ hrj h₁ _ _ hmove) (z (a j))

/-- Any two arbitrary microscopic realizations of the same separated
physical tuple have asymptotically equal normalized moments. -/
theorem moving_difference (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (hc : IsNormalizedConformalField μ Δ) (hx : Function.Injective x) (ha : IsVanishingMesh a)
    (hu : ∀ i, Tendsto (fun j => latticePoint (a j) (u j i)) atTop (𝓝 (x i)))
    (hv : ∀ i, Tendsto (fun j => latticePoint (a j) (v j i)) atTop (𝓝 (x i))) :
    Tendsto (fun j => (z (a j) : ℝ) ^ m * ((∫ σ, ∏ i, spinValue σ (u j i) ∂ν.val.toMeasure) -
      (∫ σ, ∏ i, spinValue σ (v j i) ∂ν.val.toMeasure))) atTop (𝓝 0) := by
  let w (s : Finset (Fin m)) (j : ℕ) (i : Fin m) := if i ∈ s then v j i else u j i
  have hw (s : Finset (Fin m)) (i : Fin m) :
      Tendsto (fun j => latticePoint (a j) (w s j i)) atTop (𝓝 (x i)) := by
    by_cases hi : i ∈ s
    · simpa only [w, hi, ite_true] using hv i
    simpa only [w, hi, ite_false] using hu i
  have h (s : Finset (Fin m)) :
      Tendsto (fun j => (z (a j) : ℝ) ^ m * ((∫ σ, ∏ i, spinValue σ (u j i) ∂ν.val.toMeasure) -
        (∫ σ, ∏ i, spinValue σ (w s j i) ∂ν.val.toMeasure))) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty =>
      simp [w]
    | @insert i s _ ih =>
      have hstep := moving_slot hl hn hc hx ha (hw s) i (v := w (insert i s))
        (hw (insert i s) i) (fun j l he => by simp [w, he])
      simpa only [add_zero, ← mul_add, sub_add_sub_cancel] using ih.add hstep
  simpa only [w, Finset.mem_univ, ite_true] using h Finset.univ

end StressTensor.Spin
end
