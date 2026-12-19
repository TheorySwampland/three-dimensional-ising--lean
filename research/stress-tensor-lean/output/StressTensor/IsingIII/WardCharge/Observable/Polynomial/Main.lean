module

public import StressTensor.IsingIII.WardCharge.Observable.Polynomial.Path
public import UniqueCFT.Field.Coupling.Shift
public import UniqueCFT.Field.GNS.Derivative
import StressTensor.Charge.Window.Test

/-! Translate the inner magnetic factors and leave the outer factors fixed.
The cutoff velocity only needs the indicated germs on the two supports. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {T : StressInsertion}

open UniqueCFT

/-- A velocity locally constant on the support has zero divergence there.
The translation of a field therefore differentiates its test with a minus sign. -/
theorem wardTest_constant (Δ : ℝ) {w : Fin 3 → RealTest} {v : Point 2} {f : RealTest}
    (h : ∀ y ∈ tsupport ⇑f, ∀ᶠ u in 𝓝 y, ∀ j, w j u = v j) :
    wardTest Δ w f = GNS.testDerivative v f := by
  have he (i : Fin 3) : (fun y => w i y * f y) = fun y => v i * f y := by
    funext y
    by_cases hy : y ∈ tsupport ⇑f
    · rw [(h y hy).self_of_nhds i]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]
  ext x
  have hd : divergence w x * f x = 0 := by
    by_cases hx : x ∈ tsupport ⇑f
    · have hz (i : Fin 3) : partialTest i (w i) x = 0 := by
        have hi : (w i : Point 2 → ℝ) =ᶠ[𝓝 x] fun _ => v i :=
          (h x hx).mono fun _ hu => hu i
        rw [Ward.partial_apply, hi.fderiv_eq, fderiv_const_apply, zero_apply]
      simp only [divergence, sum_apply, hz, Finset.sum_const_zero, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hv : (∑ j, v j • (Pi.single j 1 : Point 2)) = v := by
    ext j
    simp [Pi.single_apply]
  rw [Charge.Window.ward_apply, hd, mul_zero, add_zero, GNS.testDerivative_apply]
  simp only [he, fderiv_const_mul f.differentiableAt, smul_apply, ← map_smul, ← map_sum, hv]

/-- The translated part of a magnetic monomial differentiates to the
same smeared stress at all orders, with no magnetic separation assumption. -/
theorem translation_moment (h : IsMagneticCFTLimit ν z μ R Δ)
    (hw : HasWardIdentity μ Δ T) {n m : ℕ} {f : Fin n → RealTest} {g : Fin m → RealTest}
    (hf : IsCompactFamily f) (hg : IsCompactFamily g) (x v : Point 2)
    (w : Fin 3 → RealTest) (hwc : IsCompactFamily w)
    (hin : ∀ i, ∀ y ∈ tsupport ⇑((f i).compSubConstCLM ℝ x),
      ∀ᶠ u in 𝓝 y, ∀ j, w j u = v j)
    (hout : ∀ i, ∀ y ∈ tsupport ⇑(g i), ∀ᶠ u in 𝓝 y, ∀ j, w j u = 0) :
    HasDerivAt (fun t : ℝ => ∫ φ, (∏ i, Coupling.shift (x + t • v) φ (f i)) *
      (∏ i, φ (g i)) ∂μ.toMeasure)
      (T.smeared (n + m) (strain w) (Fin.append (fun i => (f i).compSubConstCLM ℝ x) g)) 0 := by
  let F (t : ℝ) := Fin.append (fun i => GNS.shift (x + t • v) (f i)) g
  have h₀ : F 0 = Fin.append (fun i => (f i).compSubConstCLM ℝ x) g := by
    simp only [F, zero_smul, add_zero, GNS.shift]
  have hc : IsCompactFamily (F 0) := by
    rw [h₀]
    intro i
    cases i using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact (hf j).comp_homeomorph (Homeomorph.subRight x)
    | right j =>
      rw [Fin.append_right]
      exact hg j
  have hq (i : Fin (n + m)) : Tendsto (fun t : ℝ => t⁻¹ • (F t i - F 0 i))
      (𝓝[≠] 0) (𝓝 (wardTest Δ w (F 0 i))) := by
    rw [h₀]
    cases i using Fin.addCases with
    | left j =>
      simp only [F, Fin.append_left, wardTest_constant Δ (hin j)]
      have he (t : ℝ) : GNS.shift (x + t • v) (f j) =
          GNS.shift (t • v) ((f j).compSubConstCLM ℝ x) := by
        rw [add_comm, GNS.shift_add]
        rfl
      simp_rw [he]
      exact GNS.tendsto_shift_quotient _ _
    | right j =>
      have hz : wardTest Δ w (g j) = 0 := by
        rw [wardTest_constant Δ (v := 0) (hout j)]
        ext u
        simp only [GNS.testDerivative_apply, map_zero, neg_zero, zero_apply]
      simp only [F, Fin.append_right, hz, sub_self, smul_zero]
      exact tendsto_const_nhds
  have hd := ward_moment_path h hw hc w hwc hq
  rw [h₀] at hd
  simpa only [mixedMoment, F, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    GNS.shift, Coupling.shift_apply] using hd

end StressTensor.IsingIII.WardCharge.Observable
end
