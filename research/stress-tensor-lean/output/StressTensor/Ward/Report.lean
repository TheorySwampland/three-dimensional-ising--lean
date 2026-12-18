module

public import StressTensor.Ward.Probe
public import StressTensor.Ward.Wick
public import StressTensor.Local.Cell
import NonzeroQFT.Magnetization

/-! Recovery of the undisturbed magnetic moments and of their first
variation from the same finite noisy experiment. The velocity is arbitrary,
and no magnetic leg is discarded near a deformed cell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isMagnetizationAtMesh)
open scoped RealInnerProductSpace Topology

variable {m : ℕ} {f : Fin m → RealTest} {a : ℝ} {D : Finset Site} {b : Site → ℝ}
    {z : ℝ → NormalizationFactor} {F : Affine.Space D → ℝ}

/-- Wick ordering compensates only the independent measurement noise. -/
def IsReadout (D : Finset Site) (b : Site → ℝ) (z : ℝ → NormalizationFactor) (a : ℝ)
    (f : Fin m → RealTest) (F : Affine.Space D → ℝ) : Prop :=
  Wick (fun i => probe D b z a (f i)) Finset.univ F

theorem exists_readout (D : Finset Site) (b : Site → ℝ)
    (z : ℝ → NormalizationFactor) (a : ℝ) (f : Fin m → RealTest) :
    ∃ F, IsReadout D b z a f F :=
  exists_wick (fun i => probe D b z a (f i)) Finset.univ

theorem IsReadout.wick (hF : IsReadout D b z a f F) :
    Wick (fun i => probe D b z a (f i)) Finset.univ F := hF

theorem IsReadout.recover (hF : IsReadout D b z a f F)
    (ha : 0 < a) (hD : Covers D a f) (hb : ∀ x ∈ D, b x ≠ 0)
    (σ : SpinConfiguration) :
    (∫ y, F (y + Affine.rawSignal D b σ) ∂stdGaussian (Affine.Space D)) =
      ∏ i, (z a : ℝ) * rawMagnetization a σ (f i) := by
  rw [hF.wick.recover]
  simp only [probe_signal ha hD hb]

theorem IsReadout.moment (hF : IsReadout D b z a f F)
    (ν : CriticalState) (ha : 0 < a) (hD : Covers D a f) (hb : ∀ x ∈ D, b x ≠ 0) :
    (∫ y, F y ∂Local.reportLaw (Affine.prior ν D) (Affine.signal D b)) =
      mixedMoment (rescaledFieldLaw ν a (z a)) f := by
  rw [hF.wick.mixture _ _ (Affine.prior_nonneg ν D) (Affine.prior_total ν D)]
  have hm : Measurable (fun σ => (z a : ℝ) • rawMagnetization a σ) :=
    (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh ha).2
  have hc : Continuous (fun ω : TemperedField => ∏ i, ω (f i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const (f i)
  rw [mixedMoment, rescaledFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable hc.aestronglyMeasurable]
  rw [← Affine.integral_signal_direction ν D b 0 0
    (fun s _ => ∏ i, ⟪probe D b z a (f i), s⟫)]
  simp only [probe_signal ha hD hb, smul_apply, smul_eq_mul]

/-- The derivative of the actual spin mixture. This includes every
magnetic slot, with multiplicities if tests coincide. -/
theorem source_prior (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ha : 0 < a) (hD : Covers D a f) (hb : ∀ x ∈ D, b x ≠ 0)
    (w : ℝ) (v : Fin 3 → RealTest) :
    (∑ ω, Affine.prior ν D ω * ∑ i,
      ⟪probe D b z a (f i), Affine.direction D b (latticeVelocity a v) (latticeGain a w v) ω⟫ *
        ∏ j ∈ Finset.univ.erase i, ⟪probe D b z a (f j), Affine.signal D b ω⟫) =
      sourceMoment ν z w a v f := by
  simp only [sourceMoment, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Affine.integral_signal_direction ν D b (latticeVelocity a v) (latticeGain a w v)
    (fun s r => ⟪probe D b z a (f i), r⟫ *
      ∏ j ∈ Finset.univ.erase i, ⟪probe D b z a (f j), s⟫)]
  simp only [probe_signal ha hD hb, probe_direction hD hb]

theorem IsReadout.score (hF : IsReadout D b z a f F)
    (ν : CriticalState) (ha : 0 < a) (hD : Covers D a f) (hb : ∀ x ∈ D, b x ≠ 0)
    (w : ℝ) (v : Fin 3 → RealTest) :
    (∫ y, Local.score (Affine.prior ν D) (Affine.signal D b)
      (Affine.direction D b (latticeVelocity a v) (latticeGain a w v)) y * F y
      ∂Local.reportLaw (Affine.prior ν D) (Affine.signal D b)) =
      sourceMoment ν z w a v f := by
  rw [hF.wick.score _ _ _ (Affine.prior_nonneg ν D) (Affine.prior_total ν D)]
  exact source_prior ν z ha hD hb w v

/-- Same identity after averaging all orders of observation and centering
the individual increments. No independence between neighboring cells of
the *signal* is required. -/
theorem IsReadout.cells (hF : IsReadout D b z a f F)
    (ν : CriticalState) (ha : 0 < a) (hD : Covers D a f) (hb : ∀ x ∈ D, b x ≠ 0)
    (w : ℝ) (v : Fin 3 → RealTest)
    {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    {ρ : Measure X} [IsProbabilityMeasure ρ] (Y : Finset ι → X → Affine.Space D)
    (hY : ∀ A, MemLp (fun x => Local.score (Affine.prior ν D) (Affine.signal D b)
      (Affine.direction D b (latticeVelocity a v) (latticeGain a w v)) (Y A x)) 2 ρ)
    (hfull : MeasurePreserving (Y Finset.univ) ρ (Local.reportLaw (Affine.prior ν D)
      (Affine.signal D b)))
    (hind : IndepFun (Y ∅) (Y Finset.univ) ρ) :
    ∑ i, covariance (Local.increment (Affine.prior ν D) (Affine.signal D b)
      (Affine.direction D b (latticeVelocity a v) (latticeGain a w v)) Y i)
      (F ∘ Y Finset.univ) ρ = sourceMoment ν z w a v f := by
  rw [Local.cell_response _ _ _ Y (Affine.prior_nonneg ν D) (Affine.prior_total ν D)
    hY hfull hind F hF.wick.cont.measurable (fun _ => hF.wick.l2 _)]
  simp_rw [hF.wick.first]
  exact source_prior ν z ha hD hb w v

end StressTensor.Ward
end
