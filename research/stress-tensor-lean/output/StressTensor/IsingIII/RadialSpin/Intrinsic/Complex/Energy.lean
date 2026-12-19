module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Complex.Coordinates

/-! The real and imaginary parts of a complex multiple stay in the
same radial energy eigenspace. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {Δ d : ℝ} {hs : IsScaleCovariant μ Δ}

private theorem mode_combination {u v : Space μ} (hu : Mode hs d u) (hv : Mode hs d v)
    (a b : ℝ) : Mode hs d (a • u + b • v) := by
  intro t ht
  rw [map_add, map_smul, map_smul, hu t ht, hv t ht, smul_add,
    smul_comm a (Real.exp _), smul_comm b (Real.exp _)]

theorem Energy.smul {x : Sphere μ} (hx : Energy hs d x) (c : ℂ) :
    Energy hs d (c • x) := by
  have he : c • x = c.re • x + c.im • (Complex.I • x) := by
    calc
      _ = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • x := by rw [Complex.re_add_im]
      _ = _ := by
        rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rfl
  rw [he, Energy, map_add, map_add, re.map_smul c.re x, re.map_smul c.im (Complex.I • x),
    im.map_smul c.re x, im.map_smul c.im (Complex.I • x), re_I, im_I, smul_neg, ← neg_smul]
  exact ⟨mode_combination hx.1 hx.2 _ _, mode_combination hx.2 hx.1 _ _⟩

end StressTensor.IsingIII.RadialSpin.Intrinsic
