module

public import StressTensor.IsingIII.DoubleCone.Total

/-! The common magnetic unitary on the original Hilbert space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum
open StressTensor.IsingIII.OPE.Buffered.Magnetic (Ordered vector gram vector_empty)
open scoped InnerProductSpace ComplexConjugate

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {X : Config 2 n} {Y : Config 2 m}

variable (hσ : IsMagneticCFTLimit ν z μ R Δ)

/-- The magnetic unitary is fixed before choosing any stress insertion. -/
def Vh : GNS.space R ≃ₗᵢ[ℂ] GNS.space R :=
  (sameGram hσ).unitary (original_total hσ) (moved_total hσ)

theorem Vh_apply (u : PatchWord) : Vh hσ (original hσ u) = moved hσ u :=
  (sameGram hσ).unitary_apply (original_total hσ) (moved_total hσ) u

theorem Vh_vector (hX : Ordered X) (hhX : Ordered (h ∘ X)) :
    Vh hσ (vector hσ X) =
      ((∏ i, euclideanScale (X i) ^ Δ : ℝ) : ℂ) • vector hσ (h ∘ X) :=
  Vh_apply hσ ⟨n, X, hX, hhX⟩

theorem Vh_vacuum : Vh hσ (GNS.vacuum R) = GNS.vacuum R := by
  have ho (Y : Config 2 0) : Ordered Y := ⟨fun i => i.elim0, fun {i} => i.elim0⟩
  simpa only [vector_empty, Fin.prod_univ_zero, Complex.ofReal_one, one_smul] using
    Vh_vector hσ (ho Fin.elim0) (ho (h ∘ Fin.elim0))

theorem Vh_unique (V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R)
    (hv : ∀ n, ∀ X : Config 2 n, Ordered X → Ordered (h ∘ X) →
      V (vector hσ X) = (pointWeight Δ X : ℂ) • vector hσ (h ∘ X)) : V = Vh hσ :=
  Unitary.ext_of_total (original_total hσ) fun u =>
    (hv u.1 u.2.val u.2.property.1 u.2.property.2).trans (Vh_apply hσ u).symm

/-- Test a vector identity against all common ordered magnetic point
clusters, in their physical normalization. -/
theorem Vh_eq_of_inner {x y : GNS.space R}
    (he : ∀ n, ∀ X : Config 2 n, Ordered X → Ordered (h ∘ X) →
      (pointWeight Δ X : ℂ) * ⟪vector hσ (h ∘ X), y⟫_ℂ = ⟪vector hσ X, x⟫_ℂ) :
    Vh hσ x = y := by
  apply Unitary.map_of_inner (moved_total hσ) (Vh_apply hσ)
  rintro ⟨k, Y, hY, hhY⟩
  simp only [moved, original, inner_smul_left, Complex.conj_ofReal]
  exact he k Y hY hhY

/-- A grading by the number of magnetic points commutes with the chart. -/
theorem Vh_commute (Γ : GNS.space R ≃ₗᵢ[ℂ] GNS.space R)
    (hΓ : ∀ n, ∀ X : Config 2 n, Ordered X →
      Γ (vector hσ X) = (-1 : ℂ) ^ n • vector hσ X) (x : GNS.space R) :
    Vh hσ (Γ x) = Γ (Vh hσ x) := by
  refine Unitary.commute (original_total hσ) (Vh_apply hσ) Γ
    (fun u => (-1 : ℂ) ^ u.1) (fun u => hΓ _ _ u.2.property.1) ?_ x
  intro u
  rw [moved, map_smul, hΓ _ _ u.2.property.2, smul_comm]

#check @Vh
#print axioms Vh
#check @Vh_apply
#print axioms Vh_apply
#check @Vh_vector
#print axioms Vh_vector
#check @Vh_vacuum
#print axioms Vh_vacuum
#check @Vh_unique
#print axioms Vh_unique
#check @Vh_eq_of_inner
#print axioms Vh_eq_of_inner
#check @Vh_commute
#print axioms Vh_commute

end StressTensor.IsingIII.DoubleCone
end
