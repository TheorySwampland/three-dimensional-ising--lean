module

public import UniqueCFT.Lattice.Report.Ambient
public import UniqueCFT.Lattice.Report.Shift

/-! Use the signed continuous observations of the actual free state
with finite outputs. A smooth signal approximation and a fixed finite
quadrature suffice. Neither error depends on the two endpoint tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Quadrature

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open Entropy (Pattern readPattern)
open Transfer (reads_pattern)
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : CriticalState} {R s H A t : Finset Site} {S T : SpinConfiguration → E}
  {ε δ η C : ℝ} {q : SimpleFunc E E} {P : Instrument ↥(nodes (stdGaussian E) q)}

theorem signed_of_gap (hs : s ⊆ R) (hh : H ⊆ R) (hp : P.sites ⊆ R)
    (hS : Transfer.Reads R S) (hT : Transfer.Reads R T)
    (hP : ∀ σ, P.kernel σ = rule q (T σ))
    (h : Transfer.ReportGap ν R s H S ε)
    (hd : (∫ σ, ‖S σ - T σ‖ ∂ν.val.toMeasure) ≤ δ)
    (he : (∫ σ, cost q (T σ) ∂ν.val.toMeasure) ≤ η) :
    P.Signed ν s H (ε + 3 * (δ + η)) := by
  intro f g hf hg
  have hu : Mixing.SpinLocal s (f ∘ readPattern s) :=
    fun σ τ e => congrArg f (reads_pattern s σ τ e)
  have hv : Mixing.SpinLocal H (g ∘ readPattern H) :=
    fun σ τ e => congrArg g (reads_pattern H σ τ e)
  have h₀ := h _ _ hu hv (fun _ => hf _) (fun _ => hg _)
  have h₁ := pairing_difference q (microscopic ν R) (Transfer.record S) (Transfer.record T)
    (f := Transfer.record (f ∘ readPattern s)) (g := Transfer.record (g ∘ readPattern H))
    (fun _ => hf _) (fun _ => hg _)
  have hl : Transfer.Reads R (fun σ => ‖S σ - T σ‖) :=
    fun σ τ e => congrArg norm (congrArg₂ (· - ·) (hS σ τ e) (hT σ τ e))
  have hm : Transfer.Reads R (fun σ => cost q (T σ)) :=
    fun σ τ e => congrArg (cost q) (hT σ τ e)
  rw [Instrument.residual_record ν P hp hs hh, show Transfer.record (R := R) P.kernel =
    rule q ∘ Transfer.record T from funext fun _ => hP _]
  refine (abs_sub_le _ _ _).trans (add_le_add h₀ (h₁.trans ?_))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Law.mean_add]
  apply add_le_add
  · exact ((microscopic ν R).mean_mono
      (fun x => shiftDistance_le_norm (Transfer.record S x) (Transfer.record T x))).trans
        ((mean_record ν hl).le.trans hd)
  · exact (mean_record ν hm).le.trans he

/-- A bound on the full endpoint marginal follows after one additional
separating surface at positive distance from the other endpoint. -/
theorem marginal_of_gap (hs : s ⊆ A) (hp : P.sites ⊆ A) (ha : A ⊆ R) (hh : H ⊆ R)
    (hS : Transfer.Reads R S) (hT : Transfer.Reads R T)
    (hP : ∀ σ, P.kernel σ = rule q (T σ))
    (h : Transfer.ReportGap ν R s H S ε)
    (hd : (∫ σ, ‖S σ - T σ‖ ∂ν.val.toMeasure) ≤ δ)
    (he : (∫ σ, cost q (T σ) ∂ν.val.toMeasure) ≤ η)
    (hcut : Entropy.Transfer.Separates ν.val A H t) (hc : 0 < C)
    (ho : Mixing.CrossRatioBound (Entropy.Transfer.pair ν.val H t) C) :
    P.marginalError ν s t ≤ C * (ε + 3 * (δ + η)) :=
  P.marginalError_of_signed ν
    (signed_of_gap (hs.trans ha) hh (hp.trans ha) hS hT hP h hd he) hs hp hcut hc ho

end UniqueCFT.Report.Quadrature
end
