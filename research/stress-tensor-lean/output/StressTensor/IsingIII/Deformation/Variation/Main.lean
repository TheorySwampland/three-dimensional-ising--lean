module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Definition
import StressTensor.IsingIII.Deformation.Variation.Action
import StressTensor.IsingIII.Deformation.Variation.Cylinder
import StressTensor.IsingIII.Deformation.Variation.Flow
import StressTensor.IsingIII.Deformation.Variation.Mean
import StressTensor.IsingIII.Deformation.Variation.Stretch
import StressTensor.IsingIII.Deformation.Main

/-! A bounded smooth cylinder separates the magnetic laws at two
arbitrarily close times. An interior time then witnesses a Ward
response exceeding any prescribed bound. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.Variation

open Filter MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.IsingIII.Deformation (singular_of_anisotropic)
open StressTensor.IsingIII.Deformation.Variation
open scoped Topology ContDiff

/-- The magnetic displacement functional is unbounded on the unit ball
of compactly supported smooth cylinders. -/
theorem unbounded_cylindrical_response (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (v : Fin 3 → RealTest) (hv : IsCompactFamily v) (hn : v ≠ 0) (M : ℝ) :
    ∃ (n : ℕ) (f : Fin n → RealTest) (G : (Fin n → ℝ) → ℝ),
      IsCompactFamily f ∧ ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ (∀ x, |G x| ≤ 1) ∧
      Integrable (fun ψ : TemperedField =>
        fderiv ℝ G (fun i => ψ (f i)) (fun i => ψ (wardTest Δ v (f i)))) μ.toMeasure ∧
      M < |∫ ψ : TemperedField,
        fderiv ℝ G (fun i => ψ (f i)) (fun i => ψ (wardTest Δ v (f i))) ∂μ.toMeasure| := by
  obtain ⟨B⟩ := exists_motion hv
  obtain ⟨p,hp⟩ := B.eventually_stretch hv hn
  have hr : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsmall := hr.const_mul M
  rw [mul_zero] at hsmall
  obtain ⟨t,ht,htr,hM,hd⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
      ((hr.eventually_lt_const B.pos).and ((hsmall.eventually_lt_const (half_pos one_pos)).and
        (hp.filter_mono (nhdsGT_le_nhdsNE 0))))).exists
  let pull (a : Test Set.univ) := B.act Δ t a.val a.property.1
  have hsing := singular_of_anisotropic h (F := B.change Δ t) (p := B.φ t p) hd
    Filter.univ_mem pull (fun a => B.pulls_act Δ t a.val a.property.1)
  have hmeas (w : Test Set.univ → RealTest) :
      Measurable (fun (ψ : TemperedField) (a : Test Set.univ) => ψ (w a)) :=
    Measurable.of_eval fun i => (continuous_eval_const (w i)).measurable
  obtain ⟨n,a,G,hG,hc,hb,hgap⟩ := exists_cylinder μ.toMeasure
    (hmeas fun i => i.val) (hmeas pull) hsing
  let u (s : ℝ) (i : Fin n) := B.act Δ s (a i).val (a i).property.1
  have hdiff : M * t < |(∫ ψ : TemperedField, G (fun i => ψ (u t i)) ∂μ.toMeasure) -
      (∫ ψ : TemperedField, G (fun i => ψ (u 0 i)) ∂μ.toMeasure)| := by
    simp only [u, B.act_zero]
    exact hM.trans hgap
  have htime (s) (hs : s ∈ Set.Icc 0 t) : |s| < B.r := by
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans_lt htr
  obtain ⟨s,_,hf,hi,hl⟩ := mean_response h (v := v) u G hG hc ht
    (fun i => B.act_smooth Δ _ _) (fun i => B.act_support hv Δ _ _)
    (fun s hs i => B.act_deriv Δ (htime s hs) _ _) hdiff
  exact ⟨n,u s,G,hf,hG,hc,hb,hi,hl⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.Variation
