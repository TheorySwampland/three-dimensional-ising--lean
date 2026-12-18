module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward
public import UniqueCFT.Conformal.CharacteristicDerivative

/-! An amplitude change at a single magnetic slot and its extension to
all slots. Product integrability is supplied by the field-limit clause.
No separation or disjointness of the magnetic windows is required. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {μ : FieldLaw} {ν : CriticalState} {z : ℝ → NormalizationFactor} {m : ℕ}

theorem integrable_products (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) :
    IntegrableFieldProducts μ :=
  fun n g => (hl.2 n g).1

theorem product_update (ω : TemperedField) (f : Fin m → RealTest) (i : Fin m) (g : RealTest) :
    ∏ j, ω (Function.update f i g j) = ω g * ∏ j ∈ Finset.univ.erase i, ω (f j) := by
  have h : (fun j => ω (Function.update f i g j)) = Function.update (fun j => ω (f j)) i (ω g) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    simp [hj]
  rw [h, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]

theorem moment_update_add_smul (hi : IntegrableFieldProducts μ) (f : Fin m → RealTest)
    (i : Fin m) (g u : RealTest) (a : ℝ) :
    mixedMoment μ (Function.update f i (g + a • u)) =
      mixedMoment μ (Function.update f i g) + a * mixedMoment μ (Function.update f i u) := by
  unfold mixedMoment
  rw [← integral_const_mul, ← integral_add (hi _ _) ((hi _ _).const_mul a)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [product_update, product_update, product_update, map_add, map_smul,
    smul_eq_mul, add_mul, mul_assoc]

theorem moment_update_smul (μ : FieldLaw) (f : Fin m → RealTest)
    (i : Fin m) (g : RealTest) (a : ℝ) :
    mixedMoment μ (Function.update f i (a • g)) =
      a * mixedMoment μ (Function.update f i g) := by
  unfold mixedMoment
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [product_update, product_update, map_smul, smul_eq_mul, mul_assoc]

/-- The sum of magnetic contacts at the scalar window ρ. -/
def contact (μ : FieldLaw) (ρ : RealTest) (f : Fin m → RealTest) : ℝ :=
  ∑ i, mixedMoment μ (Function.update f i (SchwartzMap.smulLeftCLM ℝ ρ (f i)))

/-- The test-side magnetic response for a fixed velocity, at any gain. -/
def response (μ : FieldLaw) (w : ℝ) (v : Fin 3 → RealTest) (f : Fin m → RealTest) : ℝ :=
  ∑ i, mixedMoment μ (Function.update f i (wardTest w v (f i)))

theorem test_gain (w : ℝ) (v : Fin 3 → RealTest) (f : RealTest) :
    wardTest w v f = wardTest 0 v f +
      (w / 3) • SchwartzMap.smulLeftCLM ℝ (divergence v) f := by
  simp [wardTest]

/-- The response changes by w/3 times the summed contact of div v.
The distinct slot indices count multiplicities even for repeated tests. -/
theorem response_gain (hi : IntegrableFieldProducts μ) (w : ℝ)
    (v : Fin 3 → RealTest) (f : Fin m → RealTest) :
    response μ w v f = response μ 0 v f + w / 3 * contact μ (divergence v) f := by
  unfold response contact
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [test_gain, moment_update_add_smul hi]

/-- All magnetic contact moments converge in the actual units z(a). -/
theorem tendsto_contact (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (ρ : RealTest) (f : Fin m → RealTest) :
    Tendsto (fun a => contact (rescaledFieldLaw ν a (z a)) ρ f)
      (𝓝[>] 0) (𝓝 (contact μ ρ f)) :=
  tendsto_finsetSum _ fun i _ => (hl.2 m
    (Function.update f i (SchwartzMap.smulLeftCLM ℝ ρ (f i)))).2.2

theorem tendsto_response (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (w : ℝ)
    (v : Fin 3 → RealTest) (f : Fin m → RealTest) :
    Tendsto (fun a => response (rescaledFieldLaw ν a (z a)) w v f)
      (𝓝[>] 0) (𝓝 (response μ w v f)) :=
  tendsto_finsetSum _ fun i _ => (hl.2 m (Function.update f i (wardTest w v (f i)))).2.2

end StressTensor.Ward
end
