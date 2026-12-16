module

public import UniqueCFT.Observation.MaskLogLimit

/-! Combine screening in the original coordinates with convergence of the
two local log likelihoods to their chart models. The chart comparison
may use a different Gaussian splitting for each mask. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {B : ℝ}

/-- Inserting a cell compares the visible record just before and just
after that insertion. Negligible changes at both masks cost nothing in
the limiting first moment. -/
theorem LimAbsMoment.replace_increment {U V u v u' v' : ∀ i, Ω i → ℝ}
    (h : LimAbsMoment l μ (fun i => (V i - U i) - (v i - u i)) B)
    (hu : LimL2Bound l μ (fun i => u i - u' i) 0)
    (hv : LimL2Bound l μ (fun i => v i - v' i) 0) :
    LimAbsMoment l μ (fun i => (V i - U i) - (v' i - u' i)) B := by
  have he := h.sub (hu.sub hv).limAbsMoment
  rw [zero_add, add_zero] at he
  apply he.congr
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  simp only [Pi.sub_apply]
  ring

namespace Tiling.MaskedLog

variable {N M K : ℕ} {s : Scale} {D : ∀ i, MaskedLog N M K (Ω i)} {b : Point 2}

/-- Screening in physical coordinates followed by replacement by a chart
model. Only the two chart comparisons actually used in the cell increment
are required. Each can be obtained from Mixture.limL2Bound_log_zero. -/
theorem screening_of_local (Q : ∀ i, ↥(grid N K) → Set Space → Ω i → ℝ)
    (hs : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S : Finset ↥(grid N K),
      let A := (gridMask N M K).cell p
      let E := (gridMask N M K).region S
      Disjoint A E →
        LimAbsMoment l μ (fun i => MaskedContrast.change (fun G => (D i).full G b) A E -
          MaskedContrast.change (Q i p) A E) (B * s.M ^ (-(s.j : ℝ))))
    (hc : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S : Finset ↥(grid N K),
      let A := (gridMask N M K).cell p
      let E := (gridMask N M K).region S
      Disjoint A E → ∀ G ∈ ({E, E ∪ A} : Set (Set Space)),
        LimL2Bound l μ (fun i => Q i p G - (D i).chart p G (gridParameter N p b)) 0) :
    Screening s l μ D b B := by
  intro p hp S hd
  let A := (gridMask N M K).cell p
  let E := (gridMask N M K).region S
  exact LimAbsMoment.replace_increment (U := fun i => (D i).full E b)
    (V := fun i => (D i).full (E ∪ A) b)
    (u := fun i => Q i p E) (v := fun i => Q i p (E ∪ A))
    (u' := fun i => (D i).chart p E (gridParameter N p b))
    (v' := fun i => (D i).chart p (E ∪ A) (gridParameter N p b))
    (hs p hp S hd) (hc p hp S hd E (by simp [E])) (hc p hp S hd (E ∪ A) (by simp [E, A]))

end Tiling.MaskedLog
end UniqueCFT.Observation
end
