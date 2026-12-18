module

public import StressTensor.Ward.Bound
public import StressTensor.Ward.Instrument
public import StressTensor.Contact.Field

/-! Signed magnetic windows on the whitened finite report. A different
cutoff and bound can be used for each leg. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Affine (Space)
open scoped RealInnerProductSpace

variable {m : ℕ} (D : Finset Site) (b w : Site → ℝ)

def detector : Space D := WithLp.toLp 2 fun x : ↥D => w x.val / b x.val

@[simp] theorem detector_apply (x : ↥D) : detector D b w x = w x.val / b x.val := rfl

theorem detector_add (v : Site → ℝ) :
    detector D b (w + v) = detector D b w + detector D b v := by
  ext
  simp [add_div]

theorem detector_sub (v : Site → ℝ) :
    detector D b (w - v) = detector D b w - detector D b v := by
  ext
  simp [sub_div]

theorem detector_inner (hb : ∀ x ∈ D, b x ≠ 0) (σ : SpinConfiguration) :
    ⟪detector D b w, Affine.rawSignal D b σ⟫ = Contact.reading D w σ := by
  rw [PiLp.inner_apply, Contact.reading, ← Finset.sum_coe_sort D]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Real.inner_apply, detector_apply, Affine.rawSignal, WithLp.ofLp_toLp]
  have hx := hb x.val x.property
  field_simp

def meshWeight (z : ℝ → NormalizationFactor) (a : ℝ) (f : RealTest) (x : Site) :=
  (z a : ℝ) * a ^ 3 * f (latticePoint a x)

theorem detector_mesh (z : ℝ → NormalizationFactor) (a : ℝ) (f : RealTest) :
    detector D b (meshWeight z a f) = probe D b z a f := rfl

variable {ν : CriticalState} {k : ℕ} {u : ℝ}

theorem detector_signal_moment (hb : ∀ x ∈ D, b x ≠ 0)
    (hl : Contact.Level ν (Contact.reading D w) k u) :
    (∑ ω, Affine.prior ν D ω * |⟪detector D b w, Affine.signal D b ω⟫| ^ (2*k)) ≤ u ^ (2*k) := by
  rw [← Affine.integral_state ν D (fun ω => |⟪detector D b w, Affine.signal D b ω⟫| ^ (2*k))]
  simp only [Affine.signal_read, detector_inner D b w hb, Nat.mul_comm 2 k, pow_mul, ← abs_pow _ k,
    sq_abs]
  exact hl.power

theorem detector_bound (hb : ∀ x ∈ D, b x ≠ 0)
    (v : Fin m → Site → ℝ) (scale : Fin m → ℝ) (hp : ∀ i, 0 < scale i)
    (hn : ∀ i, ‖detector D b (v i)‖ ≤ scale i)
    (hs : ∀ i, Contact.Level ν (Contact.reading D (v i)) (m+1) (scale i)) :
    (∫ y, polynomial (fun i => detector D b (v i)) Finset.univ y ^ 2
      ∂Local.reportLaw (Affine.prior ν D) (Affine.signal D b)) ≤
      readoutCost m * (∏ i, scale i)^2 :=
  readout_bound _ _ (Affine.prior_nonneg ν D) (Affine.prior_total ν D)
    _ scale hp hn (fun i => detector_signal_moment D b (v i) hb (hs i))

end StressTensor.Ward
end
