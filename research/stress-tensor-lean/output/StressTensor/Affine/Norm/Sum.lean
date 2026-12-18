module

public import StressTensor.Affine.Norm.Interface
public import UniqueCFT.Observation.Entropy.Parameter

/-! The finite score depends only on the velocity at observed sites.
This allows exact summation over a partition cut off outside the report. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Transfer UniqueCFT.Entropy

variable (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)

theorem score_congr {u v : Site → Point 2} (h : ∀ i ∈ D, u i = v i) :
    score ν D b u 0 = score ν D b v 0 := by
  have he : direction D b u 0 = direction D b v 0 := by
    funext ω
    ext i
    simp only [direction, record, rawDirection, change, WithLp.ofLp_toLp, h i.val i.property]
  rw [score, score, he]

theorem score_scalar (a : ℝ) (u : Site → Point 2) (y : Space D) :
    score ν D b (a • u) 0 y = a * score ν D b u 0 y := by
  simpa only [smul_zero] using score_smul ν D b u 0 a y

theorem score_null (y : Space D) : score ν D b 0 0 y = 0 := by
  simpa only [zero_smul, zero_mul] using score_scalar ν D b 0 0 y

variable {J : Type*} (s : Finset J) (u : J → Site → Point 2)

theorem score_sum (y : Space D) :
    score ν D b (∑ i ∈ s, u i) 0 y = ∑ i ∈ s, score ν D b (u i) 0 y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using score_null ν D b y
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simpa only [add_zero] using score_add ν D b (u i) 0 (∑ j ∈ s, u j) 0 y

theorem sum_l2 {ρ : Measure (Space D)} {C : ℝ} {v : Site → Point 2}
    (he : ∀ i ∈ D, ∑ j ∈ s, u j i = v i)
    (h : ∀ j ∈ s, L2Bound ρ (score ν D b (u j) 0) C) :
    L2Bound ρ (score ν D b v 0) (s.card * C) := by
  have hv : score ν D b (∑ i ∈ s, u i) 0 = score ν D b v 0 := by
    apply score_congr
    intro i hi
    rw [Finset.sum_apply, he i hi]
  have hb := L2Bound.sum s (X := fun j => score ν D b (u j) 0) (e := fun _ => C) h
  rw [Finset.sum_const, nsmul_eq_mul] at hb
  rw [← hv]
  exact hb.congr (.of_forall fun y => (score_sum ν D b s u y).symm)

theorem axis_sum (v : Site → Point 2) (i : Site) :
    ∑ d, axis (fun z => v z d) d i = v i := by
  ext j
  simp [axis, Finset.sum_apply, Pi.single_apply]

theorem axis_l2 {ρ : Measure (Space D)} {C : ℝ} {v : Site → Point 2}
    (h : ∀ d, L2Bound ρ (score ν D b (axis (fun z => v z d) d) 0) C) :
    L2Bound ρ (score ν D b v 0) (3*C) := by
  simpa using
    sum_l2 ν D b Finset.univ (fun d => axis (fun z => v z d) d) (v := v)
      (fun i _ => axis_sum v i) (fun d _ => h d)

end StressTensor.Affine.Norm
end
