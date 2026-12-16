module

public import UniqueCFT.Lattice.SignedPivot.Odd
public import UniqueCFT.Lattice.Sharp.Support
public import UniqueCFT.Lattice.Report.Annulus
import NonzeroQFT.Magnetization
import Mathlib.Tactic.Positivity

/-! Physical support of the fixed probes implies exact lattice support.
The spin reversal of an exponential reading yields the desired odd test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling Mixing
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rawMagnetization_apply_eq_tsum latticeRadius mem_box_iff_latticeRadius_le)

def positiveReading (ν : CriticalState) (p : NormalizationTest) (n : ℕ) (f : RealTest)
    (σ : SpinConfiguration) := Real.exp (normalizedMagnetization ν p (n : ℝ)⁻¹ σ f)

variable (ν : CriticalState) (p : NormalizationTest) {n : ℕ} {f : RealTest}

theorem positive_odd (hn : 0 < n) (f : RealTest) :
    oddPart (positiveReading ν p n f) = sinhReading ν p n f := by
  let a := (n : ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hr (σ : SpinConfiguration) :
      normalizedMagnetization ν p a (fun i => !σ i) f =
        -normalizedMagnetization ν p a σ f := by
    have he (τ : SpinConfiguration) : rawMagnetization a τ f =
        ∑' i, a^3 * spinValue τ i * f (latticePoint a i) := rawMagnetization_apply_eq_tsum ha τ f
    have hs (i : Site) : spinValue (fun i => !σ i) i = -spinValue σ i := by
      unfold spinValue
      cases h : σ i <;> norm_num [h]
    change (normalization ν p a)⁻¹ * rawMagnetization a _ f =
      -((normalization ν p a)⁻¹ * rawMagnetization a σ f)
    simp only [he, hs, mul_neg, neg_mul, tsum_neg]
  funext σ
  rw [oddPart, positiveReading, positiveReading, sinhReading, Real.sinh_eq, hr]

theorem positive_inner (hn : 0 < n) (hf : WindowTest (1/2) 1 f) :
    SpinLocal (inner n) (positiveReading ν p n f) := by
  have ha : 0 < (n:ℝ)⁻¹ := by positivity
  obtain ⟨S, hS, hl⟩ := exists_spin_local ν p ha hf.1
  have hsub : S ⊆ inner n := by
    intro i hi
    have ht := (hf.2.2 (hS i hi)).2
    rw [Report.Annulus.physical_norm ha] at ht
    apply mem_box_iff_latticeRadius_le.mpr
    apply (Nat.cast_le (α := ℝ)).mp
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    simpa only [mul_one] using ((inv_mul_lt_iff₀ hn').mp ht).le
  exact fun σ τ hσ => congrArg Real.exp ((hl.mono hsub) σ τ hσ)

theorem positive_outer (hn : 0 < n) (hf : WindowTest 2 3 f) :
    SpinLocal (outer n) (positiveReading ν p n f) := by
  have ha : 0 < (n:ℝ)⁻¹ := by positivity
  obtain ⟨S, hS, hl⟩ := exists_spin_local ν p ha hf.1
  have hsub : S ⊆ outer n := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := hf.2.2 (hS i hi)
    rw [Report.Annulus.physical_norm ha] at h₁ h₂
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have hr : 2*n < latticeRadius i ∧ latticeRadius i ≤ 3*n := by
      rw [← Nat.cast_lt (α := ℝ), ← Nat.cast_le (α := ℝ)]
      push_cast
      simpa only [mul_comm (n:ℝ)] using
        And.intro ((lt_inv_mul_iff₀ hn').mp h₁) ((inv_mul_lt_iff₀ hn').mp h₂).le
    exact Finset.mem_sdiff.mpr ⟨mem_box_iff_latticeRadius_le.mpr hr.2,
      fun hx => hr.1.not_ge (mem_box_iff_latticeRadius_le.mp hx)⟩
  exact fun σ τ hσ => congrArg Real.exp ((hl.mono hsub) σ τ hσ)

end UniqueCFT.SignedPivot
end
