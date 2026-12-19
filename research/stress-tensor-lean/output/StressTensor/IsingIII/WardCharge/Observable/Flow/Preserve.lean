module

public import StressTensor.IsingIII.WardCharge.Observable.Flow.Response
public import StressTensor.IsingIII.WardCharge.Observable.Flow.Reading
import StressTensor.IsingIII.WardCharge.Observable.Flow.Law.Main
import StressTensor.IsingIII.WardCharge.Observable.Flow.Vanishing.Main
import Mathlib.Analysis.Calculus.MeanValue

/-! The total conformal charge vanishes against every local interior
observation. Along the moving interior probes this makes all moments
constant and gives preservation of the local law. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Flow

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open ConformalCharge (Generator strainWindow)
open StressTensor.IsingIII.WardCharge.Conformal (field field_compact)
open UniqueCFT.Coupling (localField localField_le)
open UniqueCFT.Radial (inside outside)
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ η : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
variable {r δ t : ℝ} {g : Generator} {χ : RealTest} {Z : TemperedField → ℝ}

private theorem constant_on_interval {F : ℝ → ℝ}
    (hd : ∀ s, |s| < δ → HasDerivAt F 0 s) (ht : |t| < δ) : F t = F 0 := by
  have h (s : ℝ) (hs : s ∈ Set.Ioo (-δ) δ) := hd s (abs_lt.mpr hs)
  have hδ := (abs_nonneg _).trans_lt ht
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (h s hs).differentiableAt.differentiableWithinAt)
    (fun {s} hs => (h s hs).deriv) (abs_lt.mp ht) ⟨neg_lt_zero.mpr hδ,hδ⟩

private theorem power_integrable (h : IsMagneticCFTLimit ν z μ R Δ)
    {v : Fin 3 → RealTest} (B : Deformation.Variation.Motion v) (hv : IsCompactFamily v)
    (s : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) (n : ℕ) :
    Integrable (fun φ => (sample B hv Δ s φ f) ^ n) μ.toMeasure := by
  simp_rw [sample_apply B hv Δ s f hf]
  simpa only [Fin.prod_const] using (h.1.2 n (fun _ => B.act Δ s f hf)).1

/-- Only events measurable in the original inner ball are asserted to
have unchanged probability. Their images are read in the enlarged ball. -/
theorem local_law (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hr : 0 < r) (hc : HasCompactSupport ⇑χ) (h₁ : ∀ u, radius u ≤ 2*r → χ u = 1)
    (h₀ : ∀ u, 3*r ≤ radius u → χ u = 0)
    (hz : StressTensor.IsingIII.WardCharge.Observable.Reading.Represents μ T r (strainWindow g χ) Z)
    (B : Deformation.Variation.Motion (field g χ hc)) (hδ : δ ≤ B.r)
    (hs : ∀ s, |s| < δ → Transported B Δ r s) :
    Reading.LocalLaw μ r δ (sample B (field_compact g hc) Δ) := by
  let P := sample B (field_compact g hc) Δ
  have hm (s : ℝ) (h' : |s| < δ) :
      Measurable[localField (inside (2*r)), localField (inside r)] (P s) :=
    local_sample B (field_compact g hc) Δ (hs s h')
  intro t ht
  refine ⟨hm t ht, preserving_of_local_moments (U := inside r) h (P t).continuous.measurable ?_⟩
  intro f hf hu n
  have hi := fun s => power_integrable h B (field_compact g hc) s f hf n
  refine ⟨hi t,?_⟩
  let F (s : ℝ) := ∫ φ, (P s φ f) ^ n ∂μ.toMeasure
  have hd (s : ℝ) (h' : |s| < δ) : HasDerivAt F 0 s := by
    have he := response h hT hr hc h₀ hz B (h'.trans_le hδ) (hs s h')
      (f := fun _ : Fin n => f) (a := Fin.elim0) (fun _ => hf)
      (fun i => Fin.elim0 i) (fun _ => hu) (fun i => Fin.elim0 i)
    have hm' : Measurable[localField (inside (2*r))] (fun φ => (P s φ f)^n) :=
      ((UniqueCFT.Coupling.measurable_eval hf hu).comp (hm s h')).pow_const n
    have hzero := interior_zero h hℓ hC hT hc h₁ g hz hm' (hi s)
    simp only [Fin.prod_const, Fin.prod_univ_zero, mul_one] at he
    refine he.congr_deriv (Eq.trans ?_ hzero)
    exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)
  have he : F t = F 0 := constant_on_interval hd ht
  simpa only [F,P,sample_zero] using he

end StressTensor.IsingIII.WardCharge.Observable.Flow
end
