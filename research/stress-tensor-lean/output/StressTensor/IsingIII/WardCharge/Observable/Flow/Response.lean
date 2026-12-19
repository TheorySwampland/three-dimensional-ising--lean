module

public import StressTensor.IsingIII.WardCharge.Observable.Translation
public import StressTensor.IsingIII.WardCharge.Observable.Flow.Sample.Main
public import StressTensor.IsingIII.WardCharge.Conformal.Cutoff
import StressTensor.IsingIII.WardCharge.Observable.Flow.Test.Main
import StressTensor.IsingIII.WardCharge.Surface.Geometry
import Mathlib.Tactic.Linarith

/-! Weak insertion formula along the local flow on products of compact
magnetic windows. The trace part of the strain is removed at the lattice
level before reading the fixed annular representative. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Flow

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open ConformalCharge (Generator strainWindow)
open StressTensor.IsingIII.WardCharge.Conformal (field field_compact)
open UniqueCFT.Coupling (localField localField_le)
open UniqueCFT.Radial (inside outside)
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ η : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
variable {r δ t : ℝ} {g : Generator} {χ : RealTest} {Z : TemperedField → ℝ}

/-- The entire transported support lies inside the layer of constant
velocity cutoff. This is uniform over all compact inner probes. -/
def Transported {v : Fin 3 → RealTest} (B : Deformation.Variation.Motion v) (Δ r t : ℝ) : Prop :=
  ∀ (f : RealTest) (hf : HasCompactSupport ⇑f), tsupport ⇑f ⊆ inside r →
    tsupport ⇑(B.act Δ t f hf) ⊆ inside (2 * r)

/-- Differentiation of an arbitrary magnetic product at time t yields
the same annular insertion regardless of its degree. -/
theorem response (h : IsMagneticCFTLimit ν z μ R Δ)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hr : 0 < r)
    (hc : HasCompactSupport ⇑χ) (h₀ : ∀ u, 3 * r ≤ radius u → χ u = 0)
    (hz : StressTensor.IsingIII.WardCharge.Observable.Reading.Represents μ T r (strainWindow g χ) Z)
    (B : Deformation.Variation.Motion (field g χ hc))
    (ht : |t| < B.r) (hts : Transported B Δ r t)
    {n m : ℕ} {f : Fin n → RealTest} {a : Fin m → RealTest}
    (hf : IsCompactFamily f) (ha : IsCompactFamily a)
    (hu : ∀ i, tsupport ⇑(f i) ⊆ inside r)
    (hv : ∀ i, tsupport ⇑(a i) ⊆ outside (4 * r)) :
    HasDerivAt (fun s : ℝ => ∫ φ, (∏ i, sample B (field_compact g hc) Δ s φ (f i)) *
      (∏ i, φ (a i)) ∂μ.toMeasure)
      (∫ φ, (∏ i, sample B (field_compact g hc) Δ t φ (f i)) * Z φ *
        (∏ i, φ (a i)) ∂μ.toMeasure) t := by
  have hv' (i : Fin m) : tsupport ⇑(a i) ⊆ outside (3 * r) :=
    fun _ h => lt_trans (by linarith only [hr] : 3*r < 4*r) (hv i h)
  have he (i : Fin m) (y : Point 2) (hy : y ∈ tsupport ⇑(a i)) :
      ∀ᶠ u in 𝓝 y, ∀ j, field g χ hc j u = 0 := by
    filter_upwards [(Surface.radius_continuous.tendsto y).eventually_const_lt (hv' i hy)]
      with u h j
    rw [Conformal.field_apply, h₀ u h.le, mul_zero]
  have hd := flow_moment h hT.ward B (field_compact g hc) ht hf ha he
  have hact : IsCompactFamily (fun i => B.act Δ t (f i) (hf i)) := fun i =>
    ((hf i).comp_homeomorph (B.φ t)).mul_left
  have happ : IsCompactFamily (Fin.append (fun i => B.act Δ t (f i) (hf i)) a) := by
    intro i
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hact j
    | right j => rw [Fin.append_right]; exact ha j
  have heq (s : ℝ) (φ : TemperedField) (i : Fin n) :=
    sample_apply B (field_compact g hc) Δ s (f i) (hf i) φ
  simp_rw [heq]
  apply hd.congr_deriv
  rw [← Conformal.smeared_window hT.smearedLimit happ g hc]
  exact read_products hz hact ha (fun i => hts _ _ (hu i)) hv'

end StressTensor.IsingIII.WardCharge.Observable.Flow
end
