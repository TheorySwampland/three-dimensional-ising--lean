module

public import UniqueCFT.Lattice.Signed.SinhApproximation
import UniqueCFT.Lattice.SignedPivot.Support

/-!
# The denominator for two positive magnetic fields

Every compact test at a fixed positive mesh depends on finitely many
spins. In particular the normalizing denominator is an ordinary finite
expectation bounded below by one. Spin reversal centers the numerator.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open MeasureTheory QFTModel.Ising3D

def coshMean (ν : CriticalState) (p : NormalizationTest) (n : ℕ) (f : RealTest) : ℝ :=
  ∫ σ, coshReading ν p n f σ ∂ν.val.toMeasure

def jointCosh (ν : CriticalState) (p : NormalizationTest) (n m : ℕ) (f h : RealTest) : ℝ :=
  ∫ σ, coshReading ν p n f σ * coshReading ν p m h σ ∂ν.val.toMeasure

variable (ν : CriticalState) (p : NormalizationTest) {n m : ℕ} {f h : RealTest}

theorem coshReading_local (hn : 0 < n) (hf : HasCompactSupport ⇑f) :
    ∃ S, SpinLocal S (coshReading ν p n f) := by
  obtain ⟨S,_,hl⟩ := Coupling.exists_spin_local ν p (by positivity : 0 < (n:ℝ)⁻¹) hf
  exact ⟨S,fun σ τ he => congrArg Real.cosh (hl σ τ he)⟩

theorem coshMean_nonneg (n : ℕ) (f : RealTest) : 0 ≤ coshMean ν p n f :=
  integral_nonneg fun _ => (Real.cosh_pos _).le

theorem jointCosh_ge_one (hn : 0 < n) (hm : 0 < m)
    (hf : HasCompactSupport ⇑f) (hh : HasCompactSupport ⇑h) :
    1 ≤ jointCosh ν p n m f h := by
  obtain ⟨_,lf⟩ := coshReading_local ν p hn hf
  obtain ⟨_,lh⟩ := coshReading_local ν p hm hh
  have he (σ : SpinConfiguration) : 1 ≤ coshReading ν p n f σ * coshReading ν p m h σ :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
  simpa [jointCosh] using integral_mono (integrable_const (1:ℝ))
    ((lf.product lh).integrable ν.val) he

theorem jointCosh_pos (hn : 0 < n) (hm : 0 < m)
    (hf : HasCompactSupport ⇑f) (hh : HasCompactSupport ⇑h) :
    0 < jointCosh ν p n m f h :=
  zero_lt_one.trans_le (jointCosh_ge_one ν p hn hm hf hh)

theorem integral_sinhReading (hn : 0 < n) (hf : HasCompactSupport ⇑f) :
    (∫ σ, sinhReading ν p n f σ ∂ν.val.toMeasure) = 0 := by
  obtain ⟨S,_,hl⟩ := Coupling.exists_spin_local ν p (by positivity : 0 < (n:ℝ)⁻¹) hf
  have le : SpinLocal S (SignedPivot.positiveReading ν p n f) :=
    fun σ τ he => congrArg Real.exp (hl σ τ he)
  rw [← SignedPivot.positive_odd ν p hn]
  simp only [SignedPivot.oddPart,integral_div]
  rw [integral_sub (le.integrable ν.val) (le.reversal.integrable ν.val),
    le.integral_reversal ν,sub_self,zero_div]

theorem sinhQuotient_mul_jointCosh (hn : 0 < n) (hm : 0 < m)
    (hf : HasCompactSupport ⇑f) (hh : HasCompactSupport ⇑h) :
    sinhQuotient ν p n m f h * jointCosh ν p n m f h =
      spinCov ν (sinhReading ν p n f) (sinhReading ν p m h) := by
  unfold spinCov
  rw [integral_sinhReading ν p hn hf,zero_mul,sub_zero,sinhQuotient]
  exact div_mul_cancel₀ _ (jointCosh_pos ν p hn hm hf hh).ne'

end UniqueCFT.Mixing
end
