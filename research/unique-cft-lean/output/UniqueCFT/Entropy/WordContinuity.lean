module

public import UniqueCFT.Entropy.WordPure
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Norm continuity of the entropy of a fixed finite factor in the vector
state. The density can have nonconstant rank along the sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : VonNeumannAlgebra H} {n : ℕ} (e : Chart A n)

theorem Chart.density_continuous : Continuous e.density := by
  apply continuous_matrix
  exact fun i j => continuous_id.inner (e.unit j i).continuous

theorem Chart.entropy_eigenvalues (Ω : H) :
    factorEntropy Ω A = -∑ i, (e.density_hermitian Ω).eigenvalues i *
      Real.log ((e.density_hermitian Ω).eigenvalues i) := by
  let h := e.density_hermitian Ω
  let V := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  let f : Chart A n := V.trans e
  have hx (x : Matrix (Fin n) (Fin n) ℂ) :
      expect Ω (f.rep x) = ∑ i, (h.eigenvalues i : ℂ) * x i i := by
    have hd := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hd
    change expect Ω (e.rep (Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary x)) = _
    rw [density_trace, Unitary.conjStarAlgAut_apply, ← mul_assoc, Matrix.trace_mul_cycle,
      ← mul_assoc, hd]
    simp [Matrix.trace]
  have hw (i : Fin n) : f.spectrum.weights Ω i = h.eigenvalues i := by
    apply Complex.ofReal_injective
    rw [Spectrum.weights, ← Ray.expect_eq]
    change expect Ω (f.rep (Matrix.single i i 1)) = _
    rw [hx]
    simp [Matrix.single_apply]
  have hf : f.spectrum.Diagonal Ω := by
    intro a ha
    obtain ⟨x, he⟩ := f.surjective ⟨a, ha⟩
    have h' : f.rep x = a := congrArg (fun z : A.toStarSubalgebra => z.val) he
    rw [← h', hx, Spectrum.mix_apply]
    simp only [hw, f.coeff]
  rw [hf.factor_eq, Spectrum.entropy]
  simp only [hw]

theorem Chart.entropy_trace (Ω : H) : factorEntropy Ω A =
    -(cfc (fun x : ℝ => x * Real.log x) (e.density Ω)).trace.re := by
  rw [e.entropy_eigenvalues, (e.density_hermitian Ω).cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp

theorem Factor.entropy_continuous (ha : Factor A) : Continuous (fun Ω : H => factorEntropy Ω A) := by
  obtain ⟨n, _, ⟨e⟩⟩ := ha
  let f : Chart A n := e
  have hc : ContinuousOn (fun B : Matrix (Fin n) (Fin n) ℂ =>
      cfc (fun x : ℝ => x * Real.log x) B) {B | B.IsHermitian} :=
    ContinuousOn.cfc_of_mem_nhdsSet _ (s := Set.univ) Filter.univ_mem
      continuousOn_id (fun _ h => isHermitian_iff_isSelfAdjoint.mp h)
      Real.continuous_mul_log.continuousOn
  have ht := hc.comp_continuous f.density_continuous (fun Ω => f.density_hermitian Ω)
  simp_rw [f.entropy_trace]
  exact (Complex.continuous_re.comp ht.matrix_trace).neg

end UniqueCFT.Entropy.PulseWord.Algebra
end
