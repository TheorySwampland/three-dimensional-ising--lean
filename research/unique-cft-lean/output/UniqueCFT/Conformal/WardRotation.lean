module

public import UniqueCFT.Conformal.WardDirection
public import UniqueCFT.Conformal.Flow
public import UniqueCFT.Field.SimilarityLaw
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Transport of the infinitesimal identity by coordinate permutations.
Orthogonal covariance of the scalar kernel supplies all necessary symmetries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology ContDiff

variable {n : ℕ} {Δ : ℝ} {K : CorrelationKernel}

private theorem perm_injective {x : Config 2 n} (hx : Function.Injective x)
    (σ : Equiv.Perm (Fin 3)) : Function.Injective (fun i => x i ∘ σ) := by
  intro i j he
  apply hx
  funext k
  obtain ⟨l, rfl⟩ := σ.surjective k
  exact congrFun he l

private theorem wardVector_perm (σ : Equiv.Perm (Fin 3)) (b y : Point 2) :
    wardVector (b ∘ σ) (y ∘ σ) = wardVector b y ∘ σ := by
  have dot (w v : Point 2) : (w ∘ σ) ⬝ᵥ (v ∘ σ) = w ⬝ᵥ v :=
    Equiv.sum_comp σ fun j => w j * v j
  rw [wardVector, wardVector, dot, sqLength, dot]
  rfl

/-- A linear reparametrization of a test line transports the derivative. -/
theorem hasDerivAt_separated_line {x : Config 2 n}
    (hx : Function.Injective x) (v : Config 2 n)
    (hs : ContDiffOn ℝ ∞ (K n) {y | Function.Injective y}) :
    HasDerivAt (fun t : ℝ => K n (x + t • v)) (fderiv ℝ (K n) x v) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hk : DifferentiableAt ℝ (K n) (x + (0 : ℝ) • v) := by
    simp only [zero_smul, add_zero]
    exact (hs.contDiffAt ((isOpen_distinct_config n).mem_nhds hx)).differentiableAt (by simp)
  apply (hk.hasFDerivAt.comp_hasDerivAt 0 hd).congr_deriv
  simp

/-- The permutation of the three coordinates need not preserve orientation. -/
theorem SimilarityCovariant.perm (h : SimilarityCovariant Δ K)
    {x : Config 2 n} (hx : Function.Injective x) (σ : Equiv.Perm (Fin 3)) :
    K n (fun i => x i ∘ σ) = K n x := by
  have hrot : (σ.permMatrix ℝ).transpose * σ.permMatrix ℝ = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]
  simpa only [one_smul, add_zero, Matrix.permMatrix_mulVec, Real.one_rpow, one_mul]
    using h n x hx (σ.permMatrix ℝ) 0 1 hrot zero_lt_one

/-- The derivative of a similarity-covariant kernel is unchanged when the
same coordinate permutation acts on points and displacements. -/
theorem SimilarityCovariant.fderiv_perm (h : SimilarityCovariant Δ K)
    (hs : ContDiffOn ℝ ∞ (K n) {y | Function.Injective y}) {x : Config 2 n}
    (hx : Function.Injective x) (v : Config 2 n) (σ : Equiv.Perm (Fin 3)) :
    fderiv ℝ (K n) (fun i => x i ∘ σ) (fun i => v i ∘ σ) = fderiv ℝ (K n) x v := by
  have hline : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have hl : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using hl.tendsto 0
  apply (hasDerivAt_separated_line (perm_injective hx σ) (fun i => v i ∘ σ) hs).unique
  apply (hasDerivAt_separated_line hx v hs).congr_of_eventuallyEq
  filter_upwards [hline ((isOpen_distinct_config n).mem_nhds hx)] with t ht
  exact h.perm (x := x + t • v) ht σ

/-- Pull back the direction as well as the insertion points. -/
theorem WardInDirection.of_perm (b : Point 2) (σ : Equiv.Perm (Fin 3))
    (h : WardInDirection Δ K (b ∘ σ))
    (hs : ∀ n, ContDiffOn ℝ ∞ (K n) {y | Function.Injective y})
    (hsim : SimilarityCovariant Δ K) : WardInDirection Δ K b := by
  intro n x hx
  have hp := h n (fun i => x i ∘ σ) (perm_injective hx σ)
  have dot (y : Point 2) : (b ∘ σ) ⬝ᵥ (y ∘ σ) = b ⬝ᵥ y :=
    Equiv.sum_comp σ fun j => b j * y j
  have hk := hsim.perm hx σ
  simp only [wardVector_perm, dot, hk] at hp
  rwa [← hsim.fderiv_perm (hs n) hx (fun i => wardVector b (x i)) σ]

/-- The time-axis Ward identity suffices on a rotation-covariant field. -/
theorem ward_identity_of_time_axis (h : WardInDirection Δ K (Pi.single 0 1))
    (hs : ∀ n, ContDiffOn ℝ ∞ (K n) {y | Function.Injective y})
    (hsim : SimilarityCovariant Δ K) : WardIdentity Δ K := by
  apply ward_identity_of_axes
  intro j
  apply WardInDirection.of_perm (Pi.single j 1) (Equiv.swap 0 j) _ hs hsim
  have he : (Pi.single j 1 : Point 2) ∘ Equiv.swap 0 j = Pi.single 0 1 := by
    funext k
    simp only [Function.comp_apply, Pi.single_apply]
    have hiff : Equiv.swap 0 j k = j ↔ k = 0 := by
      simpa only [Equiv.swap_apply_left] using (Equiv.swap 0 j).injective.eq_iff (a := k) (b := 0)
    simp only [hiff]
  rwa [he]

end UniqueCFT
end
