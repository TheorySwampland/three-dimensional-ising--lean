module

public import StressTensor.IsingIII.OPE.Buffered.Extension
public import StressTensor.IsingIII.OPE.Buffered.Total
public import StressTensor.Probe.Law
public import UniqueCFT.Conformal.Spectrum.Actual

/-! Two-sided extension on the original magnetic reconstruction.
Each side uses strictly ordered Euclidean tests beyond its own cut.
The representing vector may depend on the fixed word on the other side. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ l r : ℝ} (h : IsMagneticCFTLimit ν z μ R Δ)

/-- Strictly ordered magnetic tests with every support beyond time t. -/
abbrev CutWord (t : ℝ) := {u : Wick.Pair.wordIndex //
  ∀ i, ∀ x ∈ tsupport ⇑(u.2.f i), t < x 0}

def cutVector {t : ℝ} (u : CutWord t) : GNS.space R :=
  (Wick.actualPair h.2.1.reconstruction).words u.val

theorem cutVector_total {t : ℝ} (ht : 0 ≤ t) :
    Wick.Total (cutVector h (t := t)) := by
  have hs := shiftedWords_total (Wick.actualPair h.2.1.reconstruction) ht
  refine Dense.mono ?_ hs
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_mono
  rintro _ ⟨u,rfl⟩
  exact ⟨⟨⟨u.1,Wick.shiftWord ht u.2⟩, shiftWord_support ht u.2⟩,rfl⟩

/-- The two cuts can be different. There is no restriction on the
operator other than bounded complex linearity. -/
theorem operator_eq_at_cuts (hl : 0 ≤ l) (hr : 0 ≤ r)
    {A B : GNS.space R →L[ℂ] GNS.space R}
    (he : ∀ u : CutWord l, ∀ v : CutWord r,
      ⟪cutVector h u, A (cutVector h v)⟫_ℂ = ⟪cutVector h u, B (cutVector h v)⟫_ℂ) : A = B :=
  operator_eq (cutVector_total h hl) (cutVector_total h hr) he

/-- Start with a magnetic word on each side. Replace the right word,
then the left. Only one vector is used at each step, with no common
operator bound on the extra insertions. -/
theorem extend_at_cuts {α β : Type*} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (L : α → GNS.space R) (U : β → GNS.space R)
    (i : CutWord l → α) (j : CutWord r → β)
    (hL : ∀ a, L (i a) = cutVector h a) (hU : ∀ b, U (j b) = cutVector h b)
    (K : α → β → ℂ) (A : GNS.space R →L[ℂ] GNS.space R)
    (hrow : ∀ a, ∃ u : GNS.space R, ∀ y, K (i a) y = ⟪u, U y⟫_ℂ)
    (hcol : ∀ y, ∃ v : GNS.space R, ∀ x, K x y = ⟪L x, v⟫_ℂ)
    (hmag : ∀ a b, K (i a) (j b) = ⟪cutVector h a, A (cutVector h b)⟫_ℂ) :
    ∀ x y, K x y = ⟪L x, A (U y)⟫_ℂ := by
  have h₁ : L ∘ i = cutVector h := funext hL
  have h₂ : U ∘ j = cutVector h := funext hU
  refine extend_matrix L U i j K A (h₁.symm ▸ cutVector_total h hl)
    (h₂.symm ▸ cutVector_total h hr) hrow hcol ?_
  intro a b
  rw [hL, hU, hmag]

end StressTensor.IsingIII.OPE.Buffered
end
