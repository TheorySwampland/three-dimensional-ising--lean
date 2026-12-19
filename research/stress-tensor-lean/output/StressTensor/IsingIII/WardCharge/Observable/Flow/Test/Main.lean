module

public import StressTensor.IsingIII.WardCharge.Observable.Flow.Test.Quotient
public import StressTensor.IsingIII.WardCharge.Observable.Polynomial.Main

/-! The Ward derivative along the actual local flow. Initial compact
tests may overlap, and the stationary exterior factors are retained. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Flow

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {T : StressInsertion} {v : Fin 3 → RealTest}

/-- A compact velocity differentiates the moving magnetic factors to the
smeared stress at the current time. It vanishes near every fixed factor. -/
theorem flow_moment (h : IsMagneticCFTLimit ν z μ R Δ) (hw : HasWardIdentity μ Δ T)
    (B : Deformation.Variation.Motion v) (hv : IsCompactFamily v)
    {t : ℝ} (ht : |t| < B.r) {n m : ℕ} {f : Fin n → RealTest} {g : Fin m → RealTest}
    (hf : IsCompactFamily f) (hg : IsCompactFamily g)
    (hout : ∀ i, ∀ y ∈ tsupport ⇑(g i), ∀ᶠ u in 𝓝 y, ∀ j, v j u = 0) :
    HasDerivAt (fun s : ℝ => ∫ φ : TemperedField, (∏ i, φ (B.act Δ s (f i) (hf i))) *
      (∏ i, φ (g i)) ∂μ.toMeasure)
      (T.smeared (n + m) (strain v) (Fin.append (fun i => B.act Δ t (f i) (hf i)) g)) t := by
  let F := fun s : ℝ => Fin.append (fun i => B.act Δ s (f i) (hf i)) g
  have hc : IsCompactFamily (F (t + 0)) := by
    intro i
    cases i using Fin.addCases with
    | left j =>
      simp only [F, Fin.append_left]
      obtain ⟨K, hK, hs⟩ := B.act_support hv Δ (f j) (hf j)
      exact hK.of_isClosed_subset (isClosed_tsupport _) (hs _)
    | right j =>
      simp only [F, Fin.append_right]
      exact hg j
  have hq (i : Fin (n + m)) :
      Tendsto (fun s : ℝ => s⁻¹ • (F (t + s) i - F (t + 0) i)) (𝓝[≠] 0)
        (𝓝 (wardTest Δ v (F (t + 0) i))) := by
    cases i using Fin.addCases with
    | left j =>
      simp only [F, Fin.append_left, add_zero]
      exact act_quotient B hv Δ ht (f j) (hf j)
    | right j =>
      have hz : wardTest Δ v (g j) = 0 := by
        rw [wardTest_constant Δ (v := 0) (hout j)]
        ext y
        simp only [UniqueCFT.GNS.testDerivative_apply, map_zero, neg_zero, zero_apply]
      simp only [F, Fin.append_right, hz, sub_self, smul_zero]
      exact tendsto_const_nhds
  have hd := ward_moment_path (F := fun s => F (t + s)) h hw hc v hv hq
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  simpa only [zero_add, add_zero, mixedMoment, F, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right] using hd

end StressTensor.IsingIII.WardCharge.Observable.Flow
end
