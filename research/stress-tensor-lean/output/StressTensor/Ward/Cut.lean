module

public import StressTensor.Ward.Offset

/-! Uniform averaging over center positions converts the local noisy
reading with remote probes to the exact physical affine cutoff. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (shiftReading)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)

variable (ν : CriticalState) {D T : Finset Site} {s : ℕ} {M : ℝ}
    {m : ℕ} (z : ℝ → NormalizationFactor) {a : ℝ} {f : Fin m → RealTest}

def Includes (D T : Finset Site) (s : ℕ) (M : ℝ) : Prop :=
  ∀ x ∈ T, translate x (Affine.domain s M) ⊆ D

def localSum (hd : Includes D T s M) (U : Site → Variation) (v : Site → Fin m → Site → ℝ) :=
  (s : ℝ)^(-3 : ℝ) * ∑ x : ↥T, anchored ν (hd x.val x.property) s x.val (U x.val) (v x.val)

def physical (H : Point 2 → Tensor) (a : ℝ) (x : Site) := affine x (H (latticePoint a x))

def cutWeights (f : Fin m → RealTest) (a ρ : ℝ) (x : Site) (j : Fin m) :=
  farWeight x ⌈ρ/a⌉₊ (meshWeight z a (f j))

theorem physical_off {H : Point 2 → Tensor} {x : Site} (hx : H (latticePoint a x) = 0) :
    physical H a x = 0 := by
  have he : Affine.velocity 0 x = 0 := funext fun _ => Matrix.zero_mulVec _
  rw [physical, hx, affine, he]
  rfl

theorem localSum_exterior {H : Point 2 → Tensor} {l ω ρ : ℝ} (hc : Covers D a f)
    (ht : ∀ x, x ∉ T → H (latticePoint a x) = 0)
    (hd : Includes D T (Affine.side l a⁻¹) (Affine.cutoff l ω a⁻¹))
    (hr : ⌊(Affine.side l a⁻¹ : ℝ) * Affine.cutoff l ω a⁻¹⌋₊ < ⌈ρ/a⌉₊) :
    localSum ν hd (physical H a) (cutWeights z f a ρ) =
      Contact.affineCut ν z (Affine.profile ν l ω) H f ρ a := by
  rw [Contact.affineCut, tsum_eq_sum (s := T)]
  · rw [← Finset.sum_coe_sort T, localSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [physical, show cutWeights z f a ρ x.val =
      (fun j => farWeight x.val ⌈ρ/a⌉₊ (meshWeight z a (f j))) from rfl,
      anchored_exterior ν z (Affine.side_pos l a⁻¹) hc (hd x.val x.property) hr]
    simp only [Affine.profile, Affine.fixed, shiftReading, Pi.smul_apply, smul_eq_mul,
      mul_assoc, integral_const_mul]
  intro x hx
  simp [ht x hx, Contact.value_zero (Affine.profile_covariant ν l ω), shiftReading]

end StressTensor.Ward
end
