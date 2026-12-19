module

public import StressTensor.IsingIII.WardCharge.Conformal.Integral
public import StressTensor.IsingIII.WardCharge.Conformal.Cutoff
public import StressTensor.IsingIII.WardCharge.Detect
import UniqueCFT.Conformal.Flow
import Mathlib.MeasureTheory.Integral.Prod

/-! A local conformal field acts on any number of separated magnetic
insertions. The cutoff may enclose several points. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology
open UniqueCFT (wardProduct tsupport_wardProduct isOpen_distinct_config)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion} {m : ℕ} {χ : RealTest} {y : Config 2 m}

private theorem singleton_eq {E : Type*} (a : E) :
    (Fin.cons a Fin.elim0 : Fin 1 → E) = ![a] := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact Fin.elim0 j

/-- On separated products the one-stress functional is the magnetic
window average of the charge. Integrate the stress coordinate first. -/
private theorem weighted_charge (ha : AgreesAtSeparation T)
    {g : Generator} (hH : IsTensorTest (strainWindow g χ))
    {f : Fin m → RealTest} (hf : IsCompactFamily f)
    (hw : ∀ y : Config 2 m, (∀ i, y i ∈ tsupport (f i : Point 2 → ℝ)) →
      ∀ u ∈ tsupport (strainWindow g χ),
        IsSeparated (Fin.cons u (Fin.elim0 : Config 2 0)) y) :
    Integrable (fun y => charge (k := 0) T.kernel Fin.elim0 y Fin.elim0 g χ *
      wardProduct f y) volume ∧
      (∫ y, charge (k := 0) T.kernel Fin.elim0 y Fin.elim0 g χ * wardProduct f y) =
        T.smeared m (strainWindow g χ) f := by
  obtain ⟨hi, he⟩ := ha m f hf _ hH (fun u hu y hy => (singleton_eq u) ▸ hw y hy u hu)
  let F := fun w : Point 2 × Config 2 m =>
    integrand (k := 0) T.kernel Fin.elim0 w.2 Fin.elim0 g χ w.1 * wardProduct f w.2
  have hF : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa only [F, integrand, wardProduct, singleton_eq] using hi
  have hI := hF.integral_prod_right
  have hE : T.smeared m (strainWindow g χ) f = ∫ w, F w ∂volume.prod volume := by
    rw [← Measure.volume_eq_prod]
    simpa only [F, integrand, wardProduct, singleton_eq] using he
  rw [integral_prod_symm _ hF] at hE
  simp only [F, integral_mul_const] at hI hE
  exact ⟨hI, hE.symm⟩

/-- Evaluate the conformal charge pointwise on a purely magnetic product.
The hypotheses require separation from the closed strain support, without
imposing a time order or choosing a distinguished magnetic label. -/
theorem charge_action (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (g : Generator) (hc : HasCompactSupport (χ : Point 2 → ℝ)) (hy : Function.Injective y)
    (hw : ∀ u ∈ tsupport (strainWindow g χ),
      IsSeparated (Fin.cons u (Fin.elim0 : Config 2 0)) y) :
    charge (k := 0) T.kernel Fin.elim0 y Fin.elim0 g χ =
      action Δ (field g χ hc) (magneticKernel T.kernel m) y := by
  have hH := window_test g hc
  refine eq_of_windows (charge_continuousAt hT.smooth hH hw Fin.elim0)
    (action_continuousAt hT.magnetic Δ _ hy)
    (inter_mem ((isOpen_distinct_config m).mem_nhds hy) (window_nhds hH hw)) ?_
  intro f hf hs
  obtain ⟨hi, hi'⟩ := weighted_charge hT.agreement hH hf fun z hz => (hs z hz).2
  obtain ⟨hj, hj'⟩ := integral_action hT.magnetic hf
    (fun z hz => (hs z (tsupport_wardProduct f hz)).1) Δ (field g χ hc)
  refine ⟨hi, hj, hi'.trans ?_⟩
  rw [smeared_window hT.smearedLimit hf g hc, hT.ward m f hf _ (field_compact g hc), hj']

end StressTensor.IsingIII.WardCharge.Conformal
end
