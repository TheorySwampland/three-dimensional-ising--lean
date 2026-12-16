module

public import UniqueCFT.Lattice.Narrow.GermSites
public import UniqueCFT.Lattice.Mixing.GermBulk
import UniqueCFT.Lattice.Observation.CellSupport
import UniqueCFT.Observation.CellCovariance

/-! Deleting the seams of a fixed grid has a uniform cost for all distant
tests and all bounded plane records. The remaining test factors through
the product of the patterns on the retained pieces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Germ

open MeasureTheory Set Bornology QFTModel.Ising3D Mixing Entropy
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical

variable {U : Set ℂ} {l D : ℝ} {S T K : Finset Site} {F H : SpinConfiguration → ℝ}

/-- A uniform estimate for deleting the seams from a plane record. -/
theorem exists_record_cost (p : Power) (ν : CriticalState) (hU : IsBounded U)
    (hl : 0 < l) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a η : ℝ} {S T : Finset Site} {F : SpinConfiguration → ℝ},
      0 < a → 0 < η → η < l / 2 → 3 * (p.b : ℝ) * (η + a) ≤ D →
      (∀ x ∈ S, x 0 = 0) → (∀ x ∈ S, planePoint a x ∈ U) →
      (∀ y ∈ T, ∀ z ∈ U, D ≤ dist (latticePoint a y) (lift z)) →
      SpinLocal T F → (∀ σ, |F σ| ≤ 1) →
      (∫ σ, (recordPrediction ν.val T S F σ -
        recordPrediction ν.val T (retained hU hl η a S) F σ) ^ 2 ∂ν.val.toMeasure) ≤
          (C * (η + a) ^ (p.α - 1 / 2)) ^ 2 := by
  obtain ⟨γ, u, v, hγ, ht⟩ := (seams_cover hU hl).tubes
  refine ⟨_, p.cost_pos (L := (eVariationOn γ (Icc u v)).toReal) ENNReal.toReal_nonneg hD, ?_⟩
  intro a η S T F ha hη hs hw hp hS hT lf hf
  let A := retained hU hl η a S
  have hA : A ⊆ S := retained_subset hU hl η a S
  have hplane : ∀ x ∈ S \ A, x 0 = 0 := fun x hx => hp x (Finset.sdiff_subset hx)
  have htube : ∀ x ∈ S \ A, InTube γ u v η (point a (1, 0) x) :=
    fun _ hx => ht _ _ (deleted_tube hU hl hs hS hx)
  have hfar : ∀ i ∈ S \ A, ∀ j ∈ T, D ≤ a * (latticeRadius (j - i) : ℝ) := by
    intro i hi j hj
    have h := hT j hj _ (hS i (Finset.sdiff_subset hi))
    rwa [lift_planePoint a (hplane i hi), Observation.site_distance ha] at h
  have h := p.record_error ν A ha hη.le hD hw hγ hplane htube hfar lf hf
  rw [Finset.union_sdiff_of_subset hA] at h
  exact h

/-- Duality moves the loss in the prediction of the distant test onto
the bounded observable being replaced. -/
theorem pairing_error (ν : ProbabilityMeasure SpinConfiguration) {ε : ℝ} (hε : 0 ≤ ε)
    (hK : K ⊆ S) (lf : SpinLocal T F) (lh : SpinLocal S H) (hh : ∀ σ, |H σ| ≤ 1)
    (he : (∫ σ, (recordPrediction ν T S F σ -
      recordPrediction ν T K F σ) ^ 2 ∂ν.toMeasure) ≤ ε ^ 2) :
    |(∫ σ, F σ * H σ ∂ν.toMeasure) -
      ∫ σ, F σ * recordPrediction ν S K H σ ∂ν.toMeasure| ≤ ε := by
  have la := recordPrediction_local ν T S F
  have lb := recordPrediction_local ν T K F
  have lc := recordPrediction_local ν S K H
  have hK' : (∫ σ, recordPrediction ν T K F σ * H σ ∂ν.toMeasure) =
      ∫ σ, F σ * recordPrediction ν S K H σ ∂ν.toMeasure := by
    rw [← recordPrediction_pair ν lf lc]
    simpa only [mul_comm] using (recordPrediction_pair ν lh lb).symm
  rw [← recordPrediction_pair ν lf lh, ← hK',
    ← integral_sub ((la.mul lh).integrable ν) (((lb.mono hK).mul lh).integrable ν)]
  simp_rw [← sub_mul]
  have ld := la.sub (lb.mono hK)
  refine abs_integral_le_integral_abs.trans
    ((integral_mono ((ld.mul lh).integrable ν).abs (ld.integrable ν).abs ?_).trans
      (Observation.integral_abs_le_of_sq (ld.memLp_two ν) hε he))
  intro σ
  simp only [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hh σ)

/-- A bounded test on the retained union is a bounded function of the
whole family of piece labels, including at incompatible label tuples. -/
theorem retained_factor (hU : IsBounded U) (hl : 0 < l) (η a : ℝ) (S : Finset Site)
    (lf : SpinLocal (retained hU hl η a S) F) (hf : ∀ σ, |F σ| ≤ 1) :
    ∃ f : (∀ i : ↥(cells hU hl), Pattern (piece U l η a i.val S)) → ℝ,
      (∀ x, |f x| ≤ 1) ∧ ∀ σ, f (fun i => readPattern (piece U l η a i.val S) σ) = F σ := by
  have hg (x : ↥(retained hU hl η a S)) : ∃ i : ↥(cells hU hl), x.val ∈ piece U l η a i.val S := by
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp x.property
    exact ⟨⟨i, hi⟩, hx⟩
  choose g h using hg
  refine ⟨fun p => F (extendSpin (retained hU hl η a S) (fun x => p (g x) ⟨x.val, h x⟩)),
    fun _ => hf _, fun σ => ?_⟩
  exact lf.factor σ

end UniqueCFT.Narrow.Germ
end
