module

public import StressTensor.IsingIII.MagneticFlow.Kernel.Tube
public import StressTensor.IsingIII.Tilt.Polarization.Wick
public import UniqueCFT.Conformal.Tube.Ordered

/-! # Wick rotation of one tensor and its coordinate derivatives -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.MagneticFlow.Kernel

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution)
open QFTInfra.Foundation.Tube (forwardTube)
open QFTInfra.Foundation.Minkowski (metric)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTInfra.OsterwalderSchraderAxiom (orderedPositiveTimeRegion)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsContinuation SeparatedKernel stressComponent wickFactor orderedTube)
open RealTime.Candidate (CompactProduct partialTest b b_mul)
open UniqueCFT.Tube (Boundary basis cbasis testDeriv tubePartial)
open scoped SchwartzMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type*} {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    {τ : JointField.TensorLabel 2 Λ} {K : SeparatedKernel Λ} {n : ℕ}

open RealTime.Candidate (Word wick_entry)
open UniqueCFT.Tube (wickLinear isOpen_tube ordered_open)

/-- Euclidean component on the whole configuration space. At a separated
configuration the distinguished insertion is its first coordinate. -/
def entry (K : SeparatedKernel Λ) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (i j : Fin 3) (X : Config 2 (n+1)) : ℂ :=
  (wickFactor i j)⁻¹ * K (n+1) (Fin.cons (τ i j) l) X

theorem entry_analytic (hK : IsContinuation W K) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (i j : Fin 3) {X : Config 2 (n+1)} (hX : Function.Injective X) :
    AnalyticAt ℝ (entry K τ l i j) X :=
  analyticAt_const.fun_mul (hK.analytic _ _ _ hX)

theorem chamber (hK : IsContinuation W K) (τ : JointField.TensorLabel 2 Λ) (l : Fin n → Λ) :
    ∃ F : Word (n+1), (∀ i j, Boundary (F i j) (marked W τ l i j)) ∧
      ∀ i j, ∀ X ∈ orderedPositiveTimeRegion 2 (n+1),
        entry K τ l i j X = (b i * b j) * F i j (wickRotate X) := by
  choose F hh hb he using fun i j => hK.ordered (n+1) (Fin.cons (τ i j) l)
  have hsub : forwardTube 2 (n+1) ⊆ orderedTube (n+1) := by
    intro z hz i hi
    have hg : ((fun a => (z ⟨i.val + 1, hi⟩ a).im) - (fun a => (z i a).im) : Point 2) ∈
        QFTInfra.Foundation.Minkowski.openFutureCone 2 := hz ⟨i.val + 1, hi⟩
    simp only [Complex.sub_im]
    exact hg
  refine ⟨F, fun i j => ⟨(hh i j).mono hsub, fun φ _ => hb i j φ⟩, ?_⟩
  intro i j X hX
  rw [entry, Tilt.inverse_wickFactor, he i j X (fun a c hac => (hX a).2 c hac)]

theorem wick_basis (k : Fin n) (i : Fin 3) :
    wickLinear n (basis k i) = b i • cbasis k i := by
  funext a r
  change wickRotate (basis k i) a r = b i • cbasis k i a r
  rw [wick_entry]
  by_cases ha : a = k
  · subst a
    by_cases hr : r = i <;> simp [basis, cbasis, hr]
  · simp [basis, cbasis, ha]

/-- The derivative of the Wick rotation contributes a second copy of the
phase of the contracted index, producing the Minkowski metric sign. -/
theorem entry_derivative {l : Fin n → Λ} {F : Word (n+1)} (i j : Fin 3)
    (hB : Boundary (F i j) (marked W τ l i j))
    (he : ∀ X ∈ orderedPositiveTimeRegion 2 (n+1),
      entry K τ l i j X = (b i * b j) * F i j (wickRotate X))
    {X : Config 2 (n+1)} (hX : X ∈ orderedPositiveTimeRegion 2 (n+1)) :
    fderiv ℝ (entry K τ l i j) X (basis 0 i) =
      b j * (metric ℂ 2 i i * fderiv ℂ (F i j) (wickRotate X) (cbasis 0 i)) := by
  have hz := IsingI.wickRotate_mem_forwardTube hX
  have hD := (hB.holo.differentiableAt ((isOpen_tube _).mem_nhds hz)).hasFDerivAt.restrictScalars ℝ
  have hd := (hD.comp X (wickLinear _).hasFDerivAt).const_mul (b i * b j)
  have heq : entry K τ l i j =ᶠ[𝓝 X] fun x => (b i * b j) * (F i j ∘ wickLinear _) x :=
    ((ordered_open _).eventually_mem hX).mono he
  rw [(hd.congr_of_eventuallyEq heq).fderiv, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', wick_basis,
    map_smul, smul_eq_mul, smul_eq_mul, ← b_mul]
  ring

end StressTensor.IsingIII.MagneticFlow.Kernel
