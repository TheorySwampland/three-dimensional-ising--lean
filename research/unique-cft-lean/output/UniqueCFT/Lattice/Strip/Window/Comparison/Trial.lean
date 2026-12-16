module

public import UniqueCFT.Lattice.Strip.Window.Comparison.Witness
public import UniqueCFT.Lattice.Strip.Window.Interior.FormAlgebra
public import UniqueCFT.Lattice.Strip.Window.Interior.Expansion

/-!
# Real tensor sums as complex variational trials

Each factor is the real restriction of an operator in one of the two
plane algebras. The three scalar tests are the real and imaginary
expansion specialized to real coefficients equal to one.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Comparison

open Entropy Kosaki PulseWord.Algebra Filter ContinuousLinearMap Interior
open scoped Topology Matrix RealInnerProductSpace TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P Q : VonNeumannAlgebra H} {m : ℕ}
    {F : RealForm E H} {A B : Fin m → H →L[ℂ] H} {a b : Fin m → E →L[ℝ] E}

def trial (hA : ∀ i, A i ∈ P) (hB : ∀ i, B i ∈ Q) : Trial P Q :=
  ⟨m, A, B, hA, hB⟩

omit [CompleteSpace E] in
theorem joint (hA : ∀ i, A i ∈ P) (hB : ∀ i, B i ∈ Q)
    (ha : ∀ i, F.Extends (A i) (a i)) (hb : ∀ i, F.Extends (B i) (b i)) (v : E) :
    (trial hA hB).joint (F.lift v) = ∑ i, F.lift (a i (b i v)) := by
  change (∑ i, A i (B i (F.lift v))) = _
  exact Finset.sum_congr rfl fun i _ => by rw [hb i, ha i]

theorem reference (hA : ∀ i, A i ∈ P) (hB : ∀ i, B i ∈ Q)
    (ha : ∀ i, F.Extends (A i) (a i)) (hb : ∀ i, F.Extends (B i) (b i)) (v : E) :
    (trial hA hB).reference (F.lift v) =
      ∑ i, F.lift (adjoint (a i) v) ⊗ₜ[ℂ] F.lift (adjoint (b i) v) := by
  change (∑ i, star (A i) (F.lift v) ⊗ₜ[ℂ] star (B i) (F.lift v)) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.extends_star (ha i), F.extends_star (hb i), star_eq_adjoint, star_eq_adjoint]

variable {U V B₀ C : ℕ → Type*}
    [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    [∀ n, Fintype (B₀ n)] [∀ n, Fintype (C n)]
    [∀ n, DecidableEq (U n)] [∀ n, DecidableEq (V n)]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {ρ : ∀ n, Matrix (U n × V n) (U n × V n) ℝ}
    {J : ∀ n, G →L[ℝ] DoubleSpace (U n) (V n) (B₀ n) (C n)}
    {T : Fin m → ∀ n, Matrix (U n × V n) (U n × V n) ℝ}
    {y : Fin m → G →L[ℝ] G}

theorem witness (hA : ∀ i, A i ∈ P) (hB : ∀ i, B i ∈ Q)
    (ha : ∀ i, F.Extends (A i) (a i)) (hb : ∀ i, F.Extends (B i) (b i)) (v : E)
    (hT : ∀ i, MatrixApproximation
      (fun n => fiberRepresentation (B₀ n × C n) (U n × V n)) J (T i) (y i))
    (hl : ∀ i, Tendsto (fun n => (ρ n * T i n).trace) atTop (𝓝 ⟪v, a i (b i v)⟫))
    (hd : ∀ i j, Tendsto (fun n => domainPair (ρ n) (T j n) (T i n)) atTop
      (𝓝 ⟪a i (b i v), a j (b j v)⟫))
    (hr : ∀ i j, Tendsto (fun n => rangePair (Mutual.product (ρ n)) (T i n) (T j n))
      atTop (𝓝 (⟪adjoint (a i) v, adjoint (a j) v⟫ * ⟪adjoint (b i) v, adjoint (b j) v⟫))) :
    Witness ρ J (F.lift v) P Q (∑ i, y i) := by
  refine ⟨trial hA hB, fun n => ∑ i, T i n, sum_approximation Finset.univ T y hT, ?_, ?_, ?_⟩
  · rw [joint hA hB ha hb, inner_sum]
    simp only [F.pairing, Complex.re_sum, Complex.ofReal_re, Matrix.mul_sum, Matrix.trace_sum]
    exact tendsto_finsetSum _ fun i _ => hl i
  · rw [joint hA hB ha hb]
    have he : ‖∑ i, F.lift (a i (b i v))‖^2 =
        ∑ j, ∑ i, ⟪a i (b i v), a j (b j v)⟫ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      simp only [sum_inner, inner_sum, F.pairing, RCLike.re_to_complex, Complex.re_sum,
        Complex.ofReal_re]
    rw [he]
    simp only [domainPair, Matrix.transpose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hd j i
  · rw [reference hA hB ha hb]
    have he : ‖∑ i, F.lift (adjoint (a i) v) ⊗ₜ[ℂ] F.lift (adjoint (b i) v)‖^2 =
        ∑ j, ∑ i, ⟪adjoint (a i) v, adjoint (a j) v⟫ *
          ⟪adjoint (b i) v, adjoint (b j) v⟫ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      simp only [sum_inner, inner_sum, TensorProduct.inner_tmul, F.pairing,
        ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.re_sum, Complex.ofReal_re]
    rw [he]
    simp only [rangePair, Matrix.transpose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hr j i

end UniqueCFT.StripWindow.Comparison

end
