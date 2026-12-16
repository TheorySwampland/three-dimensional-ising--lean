module

public import UniqueCFT.Entropy.WordSpectrum
import Mathlib.Analysis.Matrix.Spectrum

/-! Choosing spectral projections in the actual concrete factor. The
density matrix is obtained by reading its matrix units in the vector
state. No faithful-state assumption is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : VonNeumannAlgebra H} {n : ℕ}

namespace Chart

variable (e : Chart A n)

theorem unit_star (i j : Fin n) : star (e.unit i j) = e.unit j i := by
  rw [unit, unit, ← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]

theorem unit_ne (i j : Fin n) : e.unit i j ≠ 0 := by
  intro h
  have he : e (Matrix.single i j 1) = e 0 := by
    rw [map_zero]
    exact Subtype.ext h
  have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) (e.injective he)
  simp at hh

def ray (i : Fin n) : Ray A where
  p := e.unit i i
  mem := e.unit_mem i i
  self := e.unit_star i i
  idem := by rw [e.unit_mul, ite_eq_left rfl]
  ne := e.unit_ne i i
  corner a ha := by
    obtain ⟨M, he⟩ := e.surjective ⟨a, ha⟩
    have hx : e.rep M = a := congrArg (fun z : A.toStarSubalgebra => z.val) he
    exact ⟨M i i, by rw [← hx, e.corner]⟩

def spectrum : Spectrum A (Fin n) where
  ray := e.ray
  total := e.sum_diag
  orth i j hij := (e.unit_mul i i j j).trans (ite_eq_right hij)

theorem coeff (x : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (e.spectrum.ray i).coeff (e.rep x) = x i i := by
  apply smul_left_injective ℂ (e.spectrum.ray i).ne
  exact ((e.spectrum.ray i).compress (e.rep_mem x)).symm.trans (e.corner x i i i i)

def density (Ω : H) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => expect Ω (e.unit j i)

theorem density_hermitian (Ω : H) : (e.density Ω).IsHermitian := by
  ext i j
  change star (expect Ω (e.unit i j)) = expect Ω (e.unit j i)
  rw [← expect_star, e.unit_star]

theorem density_trace (Ω : H) (x : Matrix (Fin n) (Fin n) ℂ) :
    expect Ω (e.rep x) = (e.density Ω * x).trace := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single x]
  simp only [map_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show Matrix.single j i (x j i) = x j i • Matrix.single j i (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

include e in
theorem diagonal_chart (Ω : H) :
    ∃ (f : Chart A n) (w : Fin n → ℂ), ∀ x,
      expect Ω (f.rep x) = ∑ i, w i * x i i := by
  let h := e.density_hermitian Ω
  let U := h.eigenvectorUnitary
  let V := Unitary.conjStarAlgAut ℂ _ U
  refine ⟨V.trans e, RCLike.ofReal ∘ h.eigenvalues, ?_⟩
  intro x
  have hd := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hd
  change expect Ω (e.rep (Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary x)) = _
  rw [density_trace, Unitary.conjStarAlgAut_apply, ← mul_assoc, Matrix.trace_mul_cycle,
    ← mul_assoc, hd]
  simp [Matrix.trace]

theorem exists_diagonal_chart (Ω : H) (e : Chart A n) :
    ∃ f : Chart A n, f.spectrum.Diagonal Ω := by
  obtain ⟨f, w, h⟩ := e.diagonal_chart Ω
  have hw (i : Fin n) : (f.spectrum.weights Ω i : ℂ) = w i := by
    rw [Spectrum.weights, ← Ray.expect_eq]
    change expect Ω (f.rep (Matrix.single i i 1)) = _
    rw [h]
    simp [Matrix.single_apply]
  refine ⟨f, ?_⟩
  intro a ha
  obtain ⟨x, he⟩ := f.surjective ⟨a, ha⟩
  have hx : f.rep x = a := congrArg (fun z : A.toStarSubalgebra => z.val) he
  rw [← hx, h, Spectrum.mix_apply]
  simp only [hw, f.coeff]

theorem exists_diagonal (Ω : H) (e : Chart A n) :
    ∃ R : Spectrum A (Fin n), R.Diagonal Ω := by
  obtain ⟨f, h⟩ := exists_diagonal_chart Ω e
  exact ⟨f.spectrum, h⟩

end Chart

theorem Factor.exists_diagonal (h : Factor A) (Ω : H) :
    ∃ n, ∃ R : Spectrum A (Fin n), R.Diagonal Ω := by
  obtain ⟨n, _, ⟨e⟩⟩ := h
  exact ⟨n, Chart.exists_diagonal Ω e⟩

end UniqueCFT.Entropy.PulseWord.Algebra
end
