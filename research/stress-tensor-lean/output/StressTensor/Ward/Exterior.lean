module

public import StressTensor.Ward.Coupling
public import StressTensor.Affine.Readout
public import StressTensor.Contact.Affine

/-! Exact comparison of the truncated, still noisy experiment with
the exterior spin reading of a translated local affine cell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (shiftReading)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {m : ℕ}
  (ν : CriticalState) {D E : Finset Site} (h : E ⊆ D) (b : Site → ℝ)
  (label : ↥E → ι) (i : ι) (U : Variation) (v : Fin m → Site → ℝ)

def truncated : ℝ :=
  ∫ σ, ∫ w, fluctuation ν E b U.1 U.2 label i σ (restrictNoise h w) *
    observed D b v σ w ∂noise D ∂ν.val.toMeasure

theorem truncated_exterior (hb : ∀ x ∈ D, b x ≠ 0) (hv : ∀ j x, x ∈ E → v j x = 0) :
    truncated ν h b label i U v =
      ∫ σ, Affine.cell ν E b U.1 U.2 label i σ *
        (∏ j, Contact.reading D (v j) σ) ∂ν.val.toMeasure := by
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hh : ∀ j (x : ↥D), x.val ∈ E → detector D b (v j) x = 0 := by
    intro j x hx
    simp only [detector_apply, hv j x.val hx, zero_div]
  change (∫ w, fluctuation ν E b U.1 U.2 label i σ (restrictNoise h w) *
    polynomial (fun j => detector D b (v j)) Finset.univ
      (w.1 + Affine.rawSignal D b σ) ∂noise D) = _
  rw [denoise_outside h (fluctuation_measurable ν E b U.1 U.2 label i σ)
    _ hh, fluctuation_mean]
  simp only [detector_inner D b _ hb]

def farWeight (o : Site) (r : ℕ) (w : Site → ℝ) (x : Site) :=
  if r ≤ latticeRadius (x - o) then w x else 0

variable (z : ℝ → NormalizationFactor) {a : ℝ} {f : Fin m → RealTest}

theorem far_reading (hc : Covers D a f) (o : Site) (r : ℕ)
    (j : Fin m) (σ : SpinConfiguration) :
    Contact.reading D (farWeight o r (meshWeight z a (f j))) σ =
      ∑' y, if r ≤ latticeRadius (y - o) then
        ((z a : ℝ) * a^3 * f j (latticePoint a y)) * spinValue σ y else 0 := by
  rw [tsum_eq_sum (s := D) (fun y hy => by simp [hc j y hy])]
  simp only [Contact.reading, farWeight, meshWeight, ite_mul, zero_mul]

variable {s : ℕ} {M : ℝ} {o : Site} {r : ℕ}

def anchored (h : E ⊆ D) (s : ℕ) (o : Site) (U : Variation) (v : Fin m → Site → ℝ) : ℝ :=
  truncated ν h (Affine.strength ν s) (Affine.label E s o) (Affine.origin E s o) U v

theorem anchored_exterior (hs : 0 < s) (hc : Covers D a f)
    (hd : translate o (Affine.domain s M) ⊆ D) (hr : ⌊(s:ℝ)*M⌋₊ < r) (A : Tensor) :
    anchored ν hd s o (affine o A) (fun j => farWeight o r (meshWeight z a (f j))) =
      ∫ σ, shiftReading o (Affine.affineIncrement ν s M A) σ *
        (∏ j, ∑' y, if r ≤ latticeRadius (y - o) then
          ((z a : ℝ) * a^3 * f j (latticePoint a y)) * spinValue σ y else 0)
          ∂ν.val.toMeasure := by
  have hoff (j : Fin m) (x : Site) (hx : x ∈ translate o (Affine.domain s M)) :
      farWeight o r (meshWeight z a (f j)) x = 0 := by
    have he := mem_box_iff_latticeRadius_le.mp (mem_translate.mp hx)
    exact ite_eq_right (not_le.mpr (lt_of_le_of_lt he hr))
  rw [anchored, truncated_exterior _ _ _ _ _ _ _
    (fun x _ => (Affine.strength_pos ν s hs x).ne') hoff, Affine.increment_shift]
  simp only [far_reading z hc]
  rfl

end StressTensor.Ward
end
