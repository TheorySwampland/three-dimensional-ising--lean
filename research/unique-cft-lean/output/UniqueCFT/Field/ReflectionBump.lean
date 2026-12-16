module

public import UniqueCFT.Field.RadialBump
public import NonzeroQFT.RegularityNativeMirror
import Mathlib.MeasureTheory.Integral.Pi

/-! Taking point limits of reflected positive-time clusters. Each cluster can
have a different number of insertions, with no ordering required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Metric Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply coordinateFieldMirror_reflect_isometry
   IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {μ : FieldLaw} {K : CorrelationKernel}

theorem coordinate_mirror_eq_time_reflection (x : Point 2) :
    (coordinateFieldMirror 0).reflect x = timeReflection 2 x := by
  funext i
  rw [coordinateFieldMirror_reflect_apply]
  by_cases hi : i = 0 <;> simp [timeReflection, hi]

/-- The profile of each test may vary with the radius. -/
theorem tendsto_mixed_moment_of_unit_bump_at (hK : RepresentsSeparatedMoments μ K)
    {n : ℕ} {x : Config 2 n} (hx : Function.Injective x)
    (f : Set.Ioi (0 : ℝ) → Fin n → RealTest)
    (hf : ∀ r i, IsUnitBumpAt (f r i) (x i) r) :
    Tendsto (fun r => mixedMoment μ (f r)) atBot (𝓝 (K n x)) := by
  have hs (r : Set.Ioi (0 : ℝ)) : tsupport (productWeight (f r)) ⊆ closedBall x (r : ℝ) := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    refine (dist_pi_le_iff r.property.le).mpr fun i => ?_
    exact (hf r i).support (Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hy) i
      (Finset.mem_univ i))
  refine tendsto_mixed_moment_of_shrinking_support hK hx f
    (fun r y => Finset.prod_nonneg fun i _ => (hf r i).nonneg _) ?_ ?_ ?_
  · intro r
    unfold productWeight
    rw [integral_fintype_prod_volume_eq_prod]
    exact Finset.prod_eq_one fun i _ => (hf r i).mass
  · intro r
    exact (isCompact_closedBall x (r : ℝ)).of_isClosed_subset (isClosed_tsupport _) (hs r)
  · intro U hU
    obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hU
    filter_upwards [eventually_le_atBot (⟨δ, hδ⟩ : Set.Ioi (0 : ℝ))] with r hr
    exact (hs r).trans ((closedBall_subset_closedBall hr).trans hsub)

/-- Opposite sides of the mirror are disjoint and reflection is injective. -/
theorem reflected_append_injective {k l : ℕ} {x : Config 2 k} {y : Config 2 l}
    (hx : ∀ i, 0 < x i 0) (hy : ∀ j, 0 < y j 0)
    (hi : Function.Injective x) (hj : Function.Injective y) :
    Function.Injective (Fin.append (fun i => timeReflection 2 (x i)) y) := by
  apply Fin.append_injective_iff.mpr
  refine ⟨?_, hj, ?_⟩
  · intro i j he
    simp only [← coordinate_mirror_eq_time_reflection] at he
    exact hi ((coordinateFieldMirror 0).reflect.injective he)
  · intro i j he
    have h := congrFun he 0
    simp only [timeReflection, ite_true] at h
    linarith only [h, hx i, hy j]

/-- A reflected moment converges to the corresponding separated point kernel. -/
theorem tendsto_reflected_moment (hK : RepresentsSeparatedMoments μ K)
    {k l : ℕ} {x : Config 2 k} {y : Config 2 l}
    (hx : ∀ i, 0 < x i 0) (hy : ∀ j, 0 < y j 0)
    (hi : Function.Injective x) (hj : Function.Injective y) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      mixedMoment μ (Fin.append (fun i => (coordinateFieldMirror 0).reflectTest
        (unitBumpTest (x i) r r.2)) (fun j => unitBumpTest (y j) r r.2)))
      atBot (𝓝 (K (k + l) (Fin.append (fun i => timeReflection 2 (x i)) y))) := by
  refine tendsto_mixed_moment_of_unit_bump_at hK
    (reflected_append_injective hx hy hi hj) _ (fun r => ?_)
  refine Fin.addCases (fun i => ?_) (fun j => ?_)
  · simp only [Fin.append_left, ← coordinate_mirror_eq_time_reflection]
    exact (isUnitBumpAt_unitBumpTest (x i) r r.2).reflect_of_isometry
      (coordinateFieldMirror_reflect_isometry 0)
  · simp only [Fin.append_right]
    exact isUnitBumpAt_unitBumpTest (y j) r r.2

end UniqueCFT
end
