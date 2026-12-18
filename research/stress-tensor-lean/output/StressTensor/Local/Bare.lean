module

public import StressTensor.Unit.Magnetic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
import NonzeroQFT.Magnetization
import NonzeroQFT.SelectionSupport
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! The unmarked exterior expectations used in centering. Translation
by any moving lattice vector is exact at each positive mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Mixing (SpinLocal shiftReading)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (exists_box_of_hasCompactSupport rawMagnetization_apply_eq_tsum)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Topology BoundedContinuousFunction

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ} {m : ℕ} {r : ℝ} {R : ℕ → ℝ}
    {f : Fin m → RealTest} {g : RealTest}

theorem raw_local (hr : 0 < r) (hg : HasCompactSupport (g : _ → ℝ)) :
    ∃ T, SpinLocal T (fun σ => rawMagnetization r⁻¹ σ g) := by
  obtain ⟨n,hn⟩ := exists_box_of_hasCompactSupport (inv_pos.mpr hr) hg
  refine ⟨box n,?_⟩
  intro σ τ he
  have hu (u : SpinConfiguration) : rawMagnetization r⁻¹ u g =
      ∑' z, (r⁻¹)^3 * spinValue u z * g (latticePoint r⁻¹ z) :=
    rawMagnetization_apply_eq_tsum (inv_pos.mpr hr) u g
  dsimp only
  rw [hu,hu]
  refine tsum_congr fun i => ?_
  by_cases hi : i ∈ box n
  · rw [spinValue,spinValue,he i hi]
  rw [show g (latticePoint r⁻¹ i) = 0 from hn _ hi,mul_zero,mul_zero]

theorem magnetic_local (z : ℝ → NormalizationFactor) (hr : 0 < r) (hf : IsCompactFamily f) :
    ∃ T, SpinLocal T (Unit.magnetic z f r) := by
  choose T hT using fun i => raw_local hr (hf i)
  refine ⟨Finset.univ.biUnion T,?_⟩
  intro σ τ he
  exact Finset.prod_congr rfl fun i hi => congrArg ((z r⁻¹ : ℝ) * ·)
    (hT i σ τ fun j hj => he j (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩))

theorem wave_local (z : ℝ → NormalizationFactor) (hr : 0 < r)
    (hg : HasCompactSupport (g : _ → ℝ)) (F : ℝ → ℝ) :
    ∃ T, SpinLocal T (fun σ => F ((z r⁻¹ : ℝ) * rawMagnetization r⁻¹ σ g)) := by
  obtain ⟨T,hT⟩ := raw_local hr hg
  exact ⟨T,fun σ τ he => congrArg (fun w => F ((z r⁻¹ : ℝ) * w)) (hT σ τ he)⟩

theorem cosine_local (z : ℝ → NormalizationFactor) (hr : 0 < r)
    (hg : HasCompactSupport (g : _ → ℝ)) :
    ∃ T, SpinLocal T (fun σ => Real.cos ((z r⁻¹ : ℝ) * rawMagnetization r⁻¹ σ g)) :=
  wave_local z hr hg _

theorem bare_magnetic_local (z : ℝ → NormalizationFactor) (hr : 0 < r)
    (hf : IsCompactFamily f) (x : Site) :
    ∃ T, SpinLocal T (fun σ => Unit.magnetic z f r (fun i => σ (i-x))) := by
  obtain ⟨T,hT⟩ := magnetic_local z hr hf
  refine ⟨translate (-x) T, fun σ τ he => ?_⟩
  exact hT _ _ fun i hi => he (i-x) (mem_translate.mpr (by simpa using hi))

theorem bare_cosine_local (z : ℝ → NormalizationFactor) (hr : 0 < r)
    (hg : HasCompactSupport (g : _ → ℝ)) (x : Site) :
    ∃ T, SpinLocal T (fun σ =>
      Real.cos ((z r⁻¹ : ℝ) * rawMagnetization r⁻¹ (fun i => σ (i-x)) g)) := by
  obtain ⟨T,hT⟩ := cosine_local z hr hg
  refine ⟨translate (-x) T, fun σ τ he => ?_⟩
  exact hT _ _ fun i hi => he (i-x) (mem_translate.mpr (by simpa using hi))

theorem bare_magnetic (h : IsMagneticCFTLimit ν z μ W Δ) (hR : Tendsto R atTop atTop)
    (hf : IsCompactFamily f) (x : ℕ → Site) :
    ∃ l : ℝ, Tendsto (fun n => ∫ σ, Unit.magnetic z f (R n) (fun i => σ (i-x n))
      ∂ν.val.toMeasure) atTop (𝓝 l) := by
  have ht := tendsto_inv_atTop_nhdsGT_zero.comp hR
  refine ⟨mixedMoment μ f, (((h.1.2 m f).2.2).comp ht).congr' ?_⟩
  filter_upwards [ht.eventually h.1.1.1,hR.eventually (eventually_gt_atTop 0)] with n hn hr
  obtain ⟨_,hT⟩ := magnetic_local z hr hf
  have hi : Continuous (fun ω : TemperedField => ∏ i, ω (f i)) :=
    continuous_finsetProd _ fun _ _ => continuous_eval_const _
  simp only [Function.comp_apply,id_eq,mixedMoment,rescaledFieldLaw,ProbabilityMeasure.toMeasure_map]
  change IsMagnetizationAtMesh (R n)⁻¹ at hn
  rw [integral_map (hn.measurable_smul (z (R n)⁻¹)).aemeasurable hi.measurable.aestronglyMeasurable]
  simp only [sub_eq_add_neg,smul_apply,smul_eq_mul]
  exact (hT.integral_translate ν (-x n)).symm

theorem bare_cosine (h : IsMagneticCFTLimit ν z μ W Δ) (hR : Tendsto R atTop atTop)
    (hf : HasCompactSupport (g : _ → ℝ)) (x : ℕ → Site) :
    ∃ l : ℝ, Tendsto (fun n => ∫ σ,
      Real.cos ((z (R n)⁻¹ : ℝ) * rawMagnetization (R n)⁻¹ (fun i => σ (i-x n)) g)
        ∂ν.val.toMeasure) atTop (𝓝 l) := by
  let F : TemperedField →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => Real.cos (ω g)) (Real.continuous_cos.comp (continuous_eval_const g)) 1
    fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have ht := tendsto_inv_atTop_nhdsGT_zero.comp hR
  have hu := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.1.1.2 F
  refine ⟨_,(hu.comp ht).congr' ?_⟩
  filter_upwards [ht.eventually h.1.1.1,hR.eventually (eventually_gt_atTop 0)] with n hn hr
  obtain ⟨_,hT⟩ := cosine_local z hr hf
  simp only [Function.comp_apply,id_eq,rescaledFieldLaw,ProbabilityMeasure.toMeasure_map]
  change IsMagnetizationAtMesh (R n)⁻¹ at hn
  rw [integral_map (hn.measurable_smul (z (R n)⁻¹)).aemeasurable F.continuous.aestronglyMeasurable]
  simp only [sub_eq_add_neg]
  exact (hT.integral_translate ν (-x n)).symm

end StressTensor.Local
end
