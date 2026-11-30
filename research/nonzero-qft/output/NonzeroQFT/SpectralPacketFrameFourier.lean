module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fourier integral in an orthonormal frame

Lebesgue measure and the angular-frequency Fourier phase transport together
from a longitudinal line and its transverse plane to Euclidean space.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace NonzeroQFT

/-- Concatenate the longitudinal coordinate and the two transverse coordinates. -/
def packetFrameCoordinates :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := by
  let e := (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 2))).trans
    (((LinearEquiv.refl ℝ ℝ).prodCongr (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ))).trans
      ((Fin.consLinearEquiv ℝ (fun _ : Fin 3 => ℝ)).trans
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm))
  refine e.isometryOfInner fun x y => ?_
  rw [PiLp.inner_apply, Fin.sum_univ_succ, WithLp.prod_inner_apply, PiLp.inner_apply]
  change inner ℝ (Fin.cons (α := fun _ : Fin 3 => ℝ) x.ofLp.1 x.ofLp.2.ofLp 0)
      (Fin.cons (α := fun _ : Fin 3 => ℝ) y.ofLp.1 y.ofLp.2.ofLp 0) +
      ∑ i : Fin 2, inner ℝ (Fin.cons (α := fun _ : Fin 3 => ℝ) x.ofLp.1 x.ofLp.2.ofLp i.succ)
        (Fin.cons (α := fun _ : Fin 3 => ℝ) y.ofLp.1 y.ofLp.2.ofLp i.succ) = _
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem packetFrameCoordinates_apply (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    packetFrameCoordinates (WithLp.toLp 2 (t, y)) = WithLp.toLp 2 (Fin.cons t y.ofLp) := rfl

@[simp] theorem packetFrameCoordinates_apply_zero (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (packetFrameCoordinates (WithLp.toLp 2 (t, y))).ofLp 0 = t := by
  simp only [packetFrameCoordinates_apply, WithLp.ofLp_toLp, Fin.cons_zero]

@[simp] theorem packetFrameCoordinates_apply_succ (t : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : (packetFrameCoordinates (WithLp.toLp 2 (t, y))).ofLp i.succ = y.ofLp i := by
  simp only [packetFrameCoordinates_apply, WithLp.ofLp_toLp, Fin.cons_succ]

section

variable {Y E : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem spectralPacketFrame_inner (e : WithLp 2 (ℝ × Y) ≃ₗᵢ[ℝ] E)
    (q : ℝ) (p : Y) (x : ℝ × Y) :
    inner ℝ (e (WithLp.toLp 2 (q, p))) (e (WithLp.toLp 2 x)) = q * x.1 + inner ℝ p x.2 := by
  rw [e.inner_map_map, WithLp.prod_inner_apply]
  change inner ℝ q x.1 + inner ℝ p x.2 = _
  rw [Real.inner_apply]

theorem spectralPacketFrame_norm (e : WithLp 2 (ℝ × Y) ≃ₗᵢ[ℝ] E) (t : ℝ) (y : Y) :
    ‖e (WithLp.toLp 2 (t, y))‖ = Real.sqrt (t ^ 2 + ‖y‖ ^ 2) := by
  rw [e.norm_map, WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖t‖ ^ 2 + ‖y‖ ^ 2) = _
  rw [Real.norm_eq_abs, sq_abs]

variable [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace E] [BorelSpace E]

/-- The orthonormal frame viewed as a measurable equivalence from the product. -/
def spectralPacketFrameMeasurableEquiv (e : WithLp 2 (ℝ × Y) ≃ₗᵢ[ℝ] E) : ℝ × Y ≃ᵐ E :=
  (MeasurableEquiv.toLp 2 (ℝ × Y)).trans e.toMeasurableEquiv

@[simp] theorem spectralPacketFrameMeasurableEquiv_apply (e : WithLp 2 (ℝ × Y) ≃ₗᵢ[ℝ] E)
    (x : ℝ × Y) : spectralPacketFrameMeasurableEquiv e x = e (WithLp.toLp 2 x) := rfl

variable [FiniteDimensional ℝ E]

theorem measurePreserving_spectralPacketFrame (e : WithLp 2 (ℝ × Y) ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (spectralPacketFrameMeasurableEquiv e) volume volume :=
  (WithLp.volume_preserving_toLp ℝ Y).trans e.measurePreserving

/-- The product Fourier integral at `(q, p)` is the ambient Fourier integral at
the frequency represented by `(q, p)` in the same orthonormal frame. -/
theorem spectralPacketFrame_fourier (e : WithLp 2 (ℝ × Y) ≃ₗᵢ[ℝ] E)
    (g : E → ℂ) (q : ℝ) (p : Y) :
    (∫ x : ℝ × Y, Complex.exp ((-(q * x.1 + inner ℝ p x.2) : ℝ) * Complex.I) *
      g (e (WithLp.toLp 2 x))) =
      ∫ z : E, Complex.exp ((-inner ℝ (e (WithLp.toLp 2 (q, p))) z : ℝ) * Complex.I) * g z := by
  rw [← (measurePreserving_spectralPacketFrame e).integral_comp']
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [spectralPacketFrameMeasurableEquiv_apply, spectralPacketFrame_inner]

end

/-- A Euclidean orthonormal frame preserves volume also in the raw coordinate type. -/
theorem measurePreserving_spectralPacketFrame_point {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
    (e : WithLp 2 (ℝ × Y) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving (fun x : ℝ × Y => (e (WithLp.toLp 2 x)).ofLp) volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 3)).comp (measurePreserving_spectralPacketFrame e)

/-- The same change of variables for a function on the coordinate realization of space. -/
theorem spectralPacketFrame_fourier_point {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
    (e : WithLp 2 (ℝ × Y) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (g : (Fin 3 → ℝ) → ℂ) (q : ℝ) (p : Y) :
    (∫ x : ℝ × Y, Complex.exp ((-(q * x.1 + inner ℝ p x.2) : ℝ) * Complex.I) *
      g (e (WithLp.toLp 2 x)).ofLp) =
      ∫ z : Fin 3 → ℝ,
        Complex.exp ((-inner ℝ (e (WithLp.toLp 2 (q, p))) (WithLp.toLp 2 z) : ℝ) * Complex.I) *
          g z := by
  rw [spectralPacketFrame_fourier e (fun z => g z.ofLp)]
  have hm : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  exact (hm.integral_comp' _).symm

end NonzeroQFT
