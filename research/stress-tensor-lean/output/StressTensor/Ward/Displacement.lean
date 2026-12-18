module

public import StressTensor.Ward.Spin
import NonzeroQFT.Magnetization

/-! The true central-difference displacement on the original spins
converges to the right-hand side of the Ward identity at every order.
Only convergence of ordinary magnetic moments is used here. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isMagnetizationAtMesh)
open scoped Topology

variable {μ : FieldLaw} {ν : CriticalState} {z : ℝ → NormalizationFactor} {m : ℕ}
    {a : ℝ} {f : Fin m → RealTest}

theorem moment_update_sum (hi : IntegrableFieldProducts μ) (f : Fin m → RealTest)
    (i : Fin m) {ι : Type*} [Fintype ι] (u : ι → RealTest) :
    mixedMoment μ (Function.update f i (∑ d, u d)) =
      ∑ d, mixedMoment μ (Function.update f i (u d)) := by
  unfold mixedMoment
  rw [← integral_finsetSum _ (fun d _ => hi m (Function.update f i (u d)))]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [product_update, map_sum, Finset.sum_mul]

private theorem split_leg (hi : IntegrableFieldProducts μ) (f : Fin m → RealTest)
    (i : Fin m) (u : Fin 3 → RealTest) (g : RealTest) (c : ℝ) :
    mixedMoment μ (Function.update f i ((∑ d, u d) + c • g)) =
      (∑ d, mixedMoment μ (Function.update f i (u d))) +
        c * mixedMoment μ (Function.update f i g) := by
  rw [moment_update_add_smul hi, moment_update_sum hi]

theorem discrete_moment_limit (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hf : IsCompactFamily f) (i : Fin m) (w : ℝ) (v : Fin 3 → RealTest) :
    Tendsto (fun a => mixedMoment (rescaledFieldLaw ν a (z a))
      (Function.update f i (discreteTest w a v (f i)))) (𝓝[>] 0)
        (𝓝 (mixedMoment μ (Function.update f i (wardTest w v (f i))))) := by
  let g := SchwartzMap.smulLeftCLM ℝ (divergence v) (f i)
  let u := fun d => -partialTest d (flux v (f i) d)
  have ht := (tendsto_finsetSum Finset.univ fun d _ =>
    central_moment hl hf i d (flux_compact v (hf i) d)).add
      ((hl.2 m (Function.update f i g)).2.2.const_mul (w / 3))
  have he : wardTest w v (f i) = (∑ d, u d) + (w / 3) • g := by
    simp only [wardTest, divergence, flux, u, g, Finset.sum_neg_distrib]
  rw [he, split_leg (integrable_products hl)]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [discreteTest, split_leg (rescaled_integrable ν ha (z a))]
  rfl

/-- The spin-side source without introducing a stress tensor or a
continuum kernel. Magnetic fields are the original normalized lattice sums. -/
def sourceMoment (ν : CriticalState) (z : ℝ → NormalizationFactor) (w a : ℝ)
    (v : Fin 3 → RealTest) (f : Fin m → RealTest) : ℝ :=
  ∑ i, ∫ σ, ((z a : ℝ) * spinAction w a v (f i) σ) *
    (∏ j ∈ Finset.univ.erase i, (z a : ℝ) * rawMagnetization a σ (f j)) ∂ν.val.toMeasure

theorem source_eq (ν : CriticalState) (z : ℝ → NormalizationFactor) (ha : 0 < a)
    (w : ℝ) (v : Fin 3 → RealTest) (f : Fin m → RealTest) :
    sourceMoment ν z w a v f =
      ∑ i, mixedMoment (rescaledFieldLaw ν a (z a))
        (Function.update f i (discreteTest w a v (f i))) := by
  apply Finset.sum_congr rfl
  intro i _
  let g := Function.update f i (discreteTest w a v (f i))
  have hm : Measurable (fun σ => (z a : ℝ) • rawMagnetization a σ) :=
    (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh ha).2
  have hc : Continuous (fun ω : TemperedField => ∏ j, ω (g j)) :=
    continuous_finsetProd _ (fun j _ => continuous_eval_const (g j))
  rw [mixedMoment, rescaledFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable hc.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [g]
  rw [product_update]
  simp only [spin_action_eq ha, smul_apply, smul_eq_mul]

/-- Full-mesh convergence for every gain and every magnetic order.
No local transformation law for the tensor enters this statement. -/
theorem source_limit (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (hf : IsCompactFamily f)
    (w : ℝ) (v : Fin 3 → RealTest) :
    Tendsto (fun a => sourceMoment ν z w a v f) (𝓝[>] 0) (𝓝 (response μ w v f)) := by
  refine (tendsto_finsetSum Finset.univ fun i _ => discrete_moment_limit hl hf i w v).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (source_eq ν z ha w v f).symm

/-- The unweighted source and the gain source differ by the exact
lattice contact. -/
theorem source_gain (ν : CriticalState) (z : ℝ → NormalizationFactor) (ha : 0 < a)
    (w : ℝ) (v : Fin 3 → RealTest) (f : Fin m → RealTest) :
    sourceMoment ν z w a v f = sourceMoment ν z 0 a v f +
      w / 3 * contact (rescaledFieldLaw ν a (z a)) (divergence v) f := by
  rw [source_eq ν z ha, source_eq ν z ha, contact, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [discreteTest, moment_update_add_smul (rescaled_integrable ν ha (z a)), discreteTest]
  simp

end StressTensor.Ward
end
