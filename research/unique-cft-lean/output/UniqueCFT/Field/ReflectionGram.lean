module

public import UniqueCFT.Field.ReflectionBump
import IsingI.Moments
import NonzeroQFT.MirrorField

/-! Reflection positivity of point insertions before scale invariance.
Shrinking the tests preserves the whole finite quadratic form. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror isUnitBumpAt_unitBumpTest unitBumpTest
   ProbeMomentsConverge HasPolynomialMirrorPositivity mirrorPolynomialPair_eq_sum)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {n : ℕ}

/-- The reflected quadratic form is nonnegative for real one-field smearings. -/
theorem reflected_smearing_nonneg (hμ : IsSubsequentialScalingLimit ν p a μ)
    (c : Fin n → ℝ) (f : Fin n → RealTest)
    (hf : ∀ i y, y 0 ≤ 0 → f i y = 0) :
    0 ≤ ∑ i, ∑ j, c i * c j *
      mixedMoment μ (Fin.append (fun _ : Fin 1 => (coordinateFieldMirror 0).reflectTest (f i))
        (fun _ : Fin 1 => f j)) := by
  have hm : ProbeMomentsConverge ν (IsingI.asProbe p) a μ :=
    (IsingI.mixed_moments_converge ν p a μ hμ).1
  have hr : HasPolynomialMirrorPositivity μ (coordinateFieldMirror 0).level
      (coordinateFieldMirror 0).reflect :=
    (coordinateFieldMirror 0).tangent_polynomialPositivity ν.property hμ.1.1 hm
  have h := (HasPolynomialMirrorPositivity.reflected (coordinateFieldMirror 0) hr
    (n := fun _ : Fin n => 1)
    (fun i => (c i : ℂ)) (fun i (_ : Fin 1) => f i) (fun i _ => hf i)).2
  rw [mirrorPolynomialPair_eq_sum μ (fun m g => (hm m g).1)] at h
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re] at h
  exact h

/-- The reflected two-point kernel is positive semidefinite at arbitrary
strictly positive-time points. Repetition across summands is allowed. -/
theorem reflected_points_nonneg (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (x : Fin n → Point 2)
    (c : Fin n → ℝ) (hx : ∀ i, 0 < x i 0) :
    0 ≤ ∑ i, ∑ j, c i * c j * K 2 ![timeReflection 2 (x i), x j] := by
  let f (r : Set.Ioi (0 : ℝ)) (i : Fin n) := unitBumpTest (x i) r r.2
  let m (r : Set.Ioi (0 : ℝ)) (i j : Fin n) :=
    mixedMoment μ (Fin.append (fun _ : Fin 1 => (coordinateFieldMirror 0).reflectTest (f r i))
      (fun _ : Fin 1 => f r j))
  have ht (i j : Fin n) : Tendsto (fun r => m r i j) atBot
      (𝓝 (K 2 ![timeReflection 2 (x i), x j])) := by
    have he : Fin.append (fun _ : Fin 1 => timeReflection 2 (x i)) (fun _ : Fin 1 => x j) =
        ![timeReflection 2 (x i), x j] := by
      funext k
      fin_cases k <;> rfl
    rw [← he]
    exact tendsto_reflected_moment hK (x := fun _ : Fin 1 => x i)
      (y := fun _ : Fin 1 => x j) (fun _ => hx i) (fun _ => hx j)
      (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
  obtain ⟨δ, hδ, hroom⟩ :=
    (coordinateFieldMirror 0).exists_positive_center_radius x hx
  refine ge_of_tendsto (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (ht i j).const_mul (c i * c j)) ?_
  filter_upwards [eventually_le_atBot (⟨δ, hδ⟩ : Set.Ioi (0 : ℝ))] with r hr
  apply reflected_smearing_nonneg hμ c (f r)
  intro i y hy
  by_contra hn
  exact (not_lt_of_ge hy) (hroom i y
    (((isUnitBumpAt_unitBumpTest (x i) r r.2).mono hr).support hn))

end UniqueCFT
end
