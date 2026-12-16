module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition

/-! The negative connected four-point function at distinct insertions.
We use the same order of pairings in the smeared and pointwise versions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- The negative fourth cumulant of a centered field tested at four windows. -/
def fourthMomentDeficit (μ : FieldLaw) (f : Fin 4 → RealTest) : ℝ :=
  mixedMoment μ ![f 0, f 1] * mixedMoment μ ![f 2, f 3] +
  mixedMoment μ ![f 0, f 2] * mixedMoment μ ![f 1, f 3] +
  mixedMoment μ ![f 0, f 3] * mixedMoment μ ![f 1, f 2] - mixedMoment μ f

/-- The sum over Wick pairings minus the fourth moment kernel. We only
evaluate this function on the open set of mutually distinct insertions. -/
def fourthKernelDeficit (K : CorrelationKernel) (x : Config 2 4) : ℝ :=
  K 2 ![x 0, x 1] * K 2 ![x 2, x 3] +
  K 2 ![x 0, x 2] * K 2 ![x 1, x 3] +
  K 2 ![x 0, x 3] * K 2 ![x 1, x 2] - K 4 x

theorem fourthMomentDeficit_eq_neg_cumulant (μ : FieldLaw) (f : Fin 4 → RealTest) :
    fourthMomentDeficit μ f = -centeredFourthCumulant μ.toMeasure (fun i ω => ω (f i)) := by
  rw [centeredFourthCumulant, neg_sub]
  simp only [fourthMomentDeficit, mixedMoment, wickSum, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem injective_pair_of_injective {n : ℕ} {x : Config 2 n} (hx : Function.Injective x)
    {i j : Fin n} (hij : i ≠ j) : Function.Injective ![x i, x j] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [hx.ne hij, (hx.ne hij).symm]

end UniqueCFT
end
