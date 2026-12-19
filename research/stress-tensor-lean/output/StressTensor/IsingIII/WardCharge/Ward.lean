module

public import StressTensor.IsingIII.WardCharge.Integral
public import StressTensor.IsingIII.WardCharge.Detect
import UniqueCFT.Conformal.Flow
import Mathlib.MeasureTheory.Integral.Prod

/-! The dilation Ward identity at separated magnetic points. The velocity
may act on several points. We retain the positional derivative for use
with a pair whose endpoints both lie inside the cutoff. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

open DilationCharge
open UniqueCFT (wardProduct tsupport_wardProduct isOpen_distinct_config)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
    {m : ℕ} {χ : RealTest} {p : Point 2} {y : Config 2 m}

private theorem singleton_eq {E : Type*} (a : E) :
    (Fin.cons a Fin.elim0 : Fin 1 → E) = ![a] := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact Fin.elim0 j

/-- Fubini at separation puts the magnetic windows on the outside.
The stress variable is integrated first, with its actual polarization. -/
private theorem weighted_charge (ha : AgreesAtSeparation T)
    (hc : HasCompactSupport (χ : Point 2 → ℝ)) {f : Fin m → RealTest} (hf : IsCompactFamily f)
    (hw : ∀ y : Config 2 m, (∀ i, y i ∈ tsupport (f i : Point 2 → ℝ)) →
      ∀ u ∈ tsupport (strainWindow χ p),
        IsSeparated (Fin.cons u (Fin.elim0 : Config 2 0)) y) :
    Integrable (fun y => charge (k := 0) T.kernel Fin.elim0 y Fin.elim0 χ p *
      wardProduct f y) volume ∧
      (∫ y, charge (k := 0) T.kernel Fin.elim0 y Fin.elim0 χ p * wardProduct f y) =
        T.smeared m (strainWindow χ p) f := by
  obtain ⟨hi,he⟩ := ha m f hf _ (strainWindow_test hc p)
    (fun u hu y hy => (singleton_eq u) ▸ hw y hy u hu)
  let F := fun w : Point 2 × Config 2 m =>
    integrand (k := 0) T.kernel Fin.elim0 w.2 Fin.elim0 χ p w.1 * wardProduct f w.2
  have hi' : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa only [F, integrand, wardProduct, singleton_eq] using hi
  have he' : T.smeared m (strainWindow χ p) f = ∫ w, F w ∂volume.prod volume := by
    rw [← Measure.volume_eq_prod]
    simpa only [F, integrand, wardProduct, singleton_eq] using he
  rw [integral_prod_symm _ hi'] at he'
  have hI := hi'.integral_prod_right
  simp only [F, integral_mul_const] at hI he'
  exact ⟨hI,he'.symm⟩

/-- Equality for every sufficiently localized product window gives
pointwise equality at every separated tuple, including equal times. -/
theorem charge_action (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hc : HasCompactSupport (χ : Point 2 → ℝ)) (hy : Function.Injective y)
    (hw : ∀ u ∈ tsupport (strainWindow χ p),
      IsSeparated (Fin.cons u (Fin.elim0 : Config 2 0)) y) :
    charge (k := 0) T.kernel Fin.elim0 y Fin.elim0 χ p =
      action Δ (velocity χ p hc) (magneticKernel T.kernel m) y := by
  refine eq_of_windows (charge_continuousAt hT.smooth hc hw Fin.elim0)
    (action_continuousAt hT.magnetic Δ _ hy)
    (inter_mem ((isOpen_distinct_config m).mem_nhds hy) (window_nhds hc hw)) ?_
  intro f hf h
  obtain ⟨hi,he⟩ := weighted_charge hT.agreement hc hf fun z hz => (h z hz).2
  obtain ⟨hj,hj'⟩ := integral_action hT.magnetic hf
    (fun z hz => (h z (tsupport_wardProduct f hz)).1) Δ (velocity χ p hc)
  refine ⟨hi,hj,he.trans ?_⟩
  rw [smeared_window hT.smearedLimit hf hc, hT.ward m f hf _ (velocity_compact hc p), hj']

end StressTensor.IsingIII.WardCharge
end
