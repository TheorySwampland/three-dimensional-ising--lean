module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
public import NonzeroQFT.InsertionPointProbe
import IsingI.Moments

/-! Mixed-degree Cauchy–Schwarz for polynomial words in the OS Hilbert
space. No point limits or temporal ordering are used here. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (FieldMirror coordinateFieldMirror)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
open scoped InnerProductSpace

variable {μ : FieldLaw} {m : FieldMirror} {n k l : ℕ}

/-- Ising I supplies the OS data of every weak variance-normalized limit,
including reflection positivity for arbitrary finite-degree words. -/
theorem os_datum_of_limit {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (m : FieldMirror) : Datum μ m :=
  datum_of_tangent ν (IsingI.asProbe p) hμ.1 (IsingI.weighted_growth ν p hμ.1)
    (IsingI.mixed_moments_converge ν p a μ hμ).1 m

/-- The reflected mixed moment pairs a k-letter word with an l-letter word. -/
def reflectedWordPair (μ : FieldLaw) (m : FieldMirror)
    (f : Fin k → RealTest) (g : Fin l → RealTest) : ℝ :=
  mixedMoment μ (Fin.append (fun i => m.reflectTest (f i)) g)

/-- A finite real block of a complex Gram matrix controls a mixed column. -/
theorem real_gram_column_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : Fin n → E) (v : E) (c : Fin n → ℝ)
    {A : Fin n → Fin n → ℝ} {b : Fin n → ℝ} {d : ℝ}
    (hu : ∀ i j, ⟪u i, u j⟫_ℂ = (A i j : ℂ))
    (hv : ∀ i, ⟪u i, v⟫_ℂ = (b i : ℂ)) (hd : ‖v‖ ^ 2 = d) :
    (∑ i, c i * b i) ^ 2 ≤ (∑ i, ∑ j, c i * c j * A i j) * d := by
  let X := ∑ i, (c i : ℂ) • u i
  have hxy : ⟪X, v⟫_ℂ = ((∑ i, c i * b i : ℝ) : ℂ) := by
    simp only [X, sum_inner, inner_smul_left, hv, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.conj_ofReal]
  have hxx : ⟪X, X⟫_ℂ = ((∑ i, ∑ j, c i * c j * A i j : ℝ) : ℂ) := by
    unfold X
    rw [sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, hu,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.conj_ofReal, mul_assoc, mul_left_comm]
  have hx : ‖X‖ ^ 2 = ∑ i, ∑ j, c i * c j * A i j := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hxx]
    rfl
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) X v) 2
  rwa [hxy, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hx, hd] at h

/-- Cauchy–Schwarz for a real linear combination of words and one other
word. Repetitions are allowed within and across all smearing families. -/
theorem reflected_word_sum_sq_le (D : Datum μ m)
    (f : Fin n → Fin k → Probe m) (c : Fin n → ℝ) (g : Fin l → Probe m) :
    (∑ i, c i * reflectedWordPair μ m (fun t => (f i t).val) (fun t => (g t).val)) ^ 2 ≤
      (∑ i, ∑ j, c i * c j *
        reflectedWordPair μ m (fun t => (f i t).val) (fun t => (f j t).val)) *
        reflectedWordPair μ m (fun t => (g t).val) (fun t => (g t).val) := by
  exact real_gram_column_sq_le
    (fun i => (word D (wordOfProbes (f i)) : Hilbert D)) (word D (wordOfProbes g)) c
    (fun i j => inner_wordOfProbes D (f i) (f j)) (fun i => inner_wordOfProbes D (f i) g)
    (norm_sq_wordOfProbes D g)

end UniqueCFT
end
