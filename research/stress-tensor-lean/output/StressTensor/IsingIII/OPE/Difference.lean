module

public import StressTensor.IsingIII.OPE.Realization
import StressTensor.IsingIII.OPE.Direction
import StressTensor.Primary.Span
import Mathlib.Tactic.Positivity

/-! Control all directions simultaneously at a fixed separation radius.
The positions and center can range over unbounded sets. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Joint
open scoped Topology

variable {η : FieldLaw} {D : ShellData η} {Δ c ρ ε : ℝ} {K : MixedKernel} {U : Set Tensor}
    {k m : ℕ}

/-- Subtraction of two errors with a common reference direction is exact. -/
theorem pairError_sub (Δ c : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (p e f v : Point 2) (s : ℝ) :
    pairError Δ c K x y A p e v s - pairError Δ c K x y A p f v s =
      pairError Δ c K x y A p e f s := by
  unfold pairError
  rw [sub_sub_sub_comm, ← sub_div, sub_sub_sub_cancel_right, ← mul_sub, ← Primary.head_sub,
    Primary.shear, Primary.shear, sub_sub_sub_cancel_right]
  rfl

private theorem orthogonal_error (h : ExteriorRepresentation D Δ c K)
    (k m : ℕ) (hρ : 0 < ρ) (hU : IsCompact U) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (p : Point 2) (x : Config 2 k) (y : Config 2 m)
      (A : Fin k → Tensor), Room x y p ρ → (∀ i, A i ∈ U) →
      ∀ e f : Point 2, radius e = 1 → radius f = 1 → e ⬝ᵥ f = 0 →
        |pairError Δ c K x y A p e f s| < ε := by
  obtain ⟨B,hB,hT,hσ⟩ := h.bound ρ hρ U hU
  have hb : 0 < B + 1 := by positivity
  have hp := pow_pos hb (k + m)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hρ)),
    h.error ρ hρ _ (div_pos hε hp)] with s hs hs' hsmall p x y A hroom hA e f he hf hef
  have hslot (i : Fin k ⊕ Fin m) :
      ∀ᵐ φ ∂η.toMeasure, |D.slot x y A ρ i φ| ≤ B + 1 := by
    cases i with
    | inl i => exact (hT (x i) (A i) (hA i)).mono fun _ h => h.trans (le_add_of_nonneg_right zero_le_one)
    | inr j => exact (hσ (y j)).mono fun _ h => h.trans (le_add_of_nonneg_right zero_le_one)
  exact (pairError_le h.coherent h.represents hroom hb.le hslot he hf hs hs').trans_lt
    ((lt_div_iff₀ hp).mp (hsmall p e f he hf hef))

/-- The threshold depends on the two arities, the polarization set and
the minimum spacing. It is uniform in all centers and both directions. -/
theorem ExteriorRepresentation.eventually_pair_lt (h : ExteriorRepresentation D Δ c K)
    (k m : ℕ) (hρ : 0 < ρ) (hU : IsCompact U) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (p : Point 2) (x : Config 2 k) (y : Config 2 m)
      (A : Fin k → Tensor), Room x y p ρ → (∀ i, A i ∈ U) →
      ∀ e f : Point 2, radius e = 1 → radius f = 1 →
        |pairError Δ c K x y A p e f s| < ε := by
  filter_upwards [orthogonal_error h k m hρ hU (half_pos hε)]
    with s hs p x y A hroom hA e f he hf
  obtain ⟨v,hv,hev,hfv⟩ := common_perpendicular he f
  have ht := hs p x y A hroom hA
  rw [← pairError_sub Δ c K x y A p e f v s]
  exact (abs_sub _ _).trans_lt ((add_lt_add (ht e v he hv hev) (ht f v hf hv hfv)).trans_eq
    (add_halves ε))

end StressTensor.IsingIII.OPE
