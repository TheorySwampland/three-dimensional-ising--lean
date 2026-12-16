module

public import UniqueCFT.Lattice.Strip.Window.Single.Reflected
public import UniqueCFT.Conformal.Transfer.ShiftProxy
import NonzeroQFT.Magnetization

/-! The lattice reflection fixing the zero plane is exactly the reflected
field sample. In particular a cylinder and its reflection can be tested
on one coupling, with no independent subsequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.Bilateral

open MeasureTheory Filter Entropy Entropy.Transfer Coupling
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum.Wick
open UniqueCFT.Transfer (Samples reflectSpin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (reflectSite reflectSite_apply rawMagnetization_apply_eq_tsum)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)

theorem reflect_twice (i : Site) : reflectSite 0 (reflectSite 0 i) = i := by
  funext j
  by_cases h : j = 0 <;> simp [reflectSite_apply,h]

theorem mirror_point (b : ℝ) (i : Site) :
    QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 (latticePoint b i) =
      latticePoint b (reflectSite 0 i) := by
  funext j
  by_cases h : j = 0 <;>
    simp [QFTInfra.OsterwalderSchraderAxiom.timeReflection, latticePoint,reflectSite_apply,h]

theorem reflect_field (ν : CriticalState) (p : NormalizationTest) {b : ℝ} (hb : 0 < b)
    (σ : SpinConfiguration) :
    normalizedMagnetization ν p b (reflectSpin σ) =
      timeMirror.sample (normalizedMagnetization ν p b σ) := by
  ext f
  rw [timeMirror_eval]
  change (normalization ν p b)⁻¹ * rawMagnetization b (reflectSpin σ) f =
    (normalization ν p b)⁻¹ * rawMagnetization b σ (reflectTest f)
  have ht (τ : SpinConfiguration) (g : RealTest) : rawMagnetization b τ g =
      ∑' i, b^3 * spinValue τ i * g (latticePoint b i) :=
    rawMagnetization_apply_eq_tsum hb τ g
  rw [ht, ht]
  apply congrArg ((normalization ν p b)⁻¹ * ·)
  let e : Site ≃ Site := ⟨reflectSite 0, reflectSite 0, reflect_twice, reflect_twice⟩
  rw [← e.tsum_eq (fun i => b^3 * spinValue σ i * reflectTest f (latticePoint b i))]
  refine tsum_congr fun i => ?_
  change _ = b^3 * spinValue σ (reflectSite 0 i) *
    reflectTest f (latticePoint b (reflectSite 0 i))
  rw [reflectTest_apply, mirror_point, reflect_twice]
  rfl

theorem samples (g : BoundedContinuousFunction TemperedField ℝ) {v : Lp ℝ 2 μ.toMeasure}
    (hv : v =ᵐ[μ.toMeasure] ⇑g) :
    Samples r (fun n σ => g (normalizedMagnetization ν p (a n) σ)) v :=
  ⟨fun n => g.continuous.measurable.comp (normalized_measurable ν p (r.limit.1.1 n)),
    _, r.sample_limit g hv, fun n => boundedSample_ae (r.measurable_field n) g⟩

end UniqueCFT.StripWindow.Interior.Bilateral
end
