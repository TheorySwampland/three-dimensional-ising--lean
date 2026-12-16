module

public import UniqueCFT.Lattice.Report.Arc.Bound.Mean
public import UniqueCFT.Lattice.Report.Arc.Bound.Scaled

/-! For a fixed finite-algebra perturbation, every real coordinate
of the posterior has a polynomial total variation bound, and an
exponential modulus beyond the fine box. These estimates are uniform
in both the observed record and the exterior fine configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y] {n : ℕ}
    {B : Null.Base A} (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading B n Y) [FiniteDimensional ℝ A]

theorem inverse_component :
    Component (n := n) w (fun j x e _ => scaleInverse w a q T j x e) := by
  have hn := mean_component w a q T (scaled_component w a q T)
  exact Component.sum (Finset.range B.order) (F := fun d j x e _ =>
    (1 - average w a q T j x e)^d) fun d => ((Component.constant w 1).sub hn).pow d

theorem estimate (l : A →ₗ[ℝ] ℝ) :
    ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) x e,
      (∑ z, |l (mass w a q T j x e z)| ≤ C*(1+(j:ℝ))^d) ∧
      ∀ m : ℕ, size n j ≤ m → ∀ e', (∀ i ∈ box m, e i = e' i) →
      ∑ z, |l (mass w a q T j x e z - mass w a q T j x e' z)| ≤
        C*(1+(j:ℝ))^d*w.value⁻¹^(m-size n j) := by
  simp only [map_sub,mass_scaled,map_smul,smul_eq_mul]
  exact weighted w a q T ((inverse_component w a q T).mul (scaled_component w a q T) l)

end UniqueCFT.Report.Arc.Posterior
end
