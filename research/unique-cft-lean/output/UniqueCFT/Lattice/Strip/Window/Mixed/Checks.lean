module

public import UniqueCFT.Lattice.Strip.Window.Mixed.Algebra
public import UniqueCFT.Lattice.Strip.Window.Dual

/-! The two exterior operations have different effective supports.
Resampling must avoid the whole endpoint. A field multiplication
only has to avoid the unmeasured spins. All closures are taken
before passing to a finite lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy MeasureTheory _root_.UniqueCFT.StripWindow.Germ Interior Set
open QFTModel.Ising3D

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {A B U V : Set ℂ} {y : Single.Plane μ →L[ℝ] Single.Plane μ}

def checks (A B U V : Set ℂ) : Set (Germ.Plane μ →L[ℝ] Germ.Plane μ) :=
  {z | ∃ u v : Option Planar.Patch,
    (closure (Side.window u) ⊆ (closure A)ᶜ ∧ closure (Side.window v) ⊆ (closure B)ᶜ ∧
      z = localUpdate r u v) ∨
    (closure (Side.window u) ⊆ (closure U)ᶜ ∧ closure (Side.window v) ⊆ (closure V)ᶜ ∧
      ∃ f g : TemperedField → ℝ,
        Measurable[Coupling.localGerm (Side.window u)] f ∧
        Measurable[Coupling.localGerm (Side.window v)] g ∧
        (∀ᵐ x ∂μ.toMeasure, |f x| ≤ 1) ∧ (∀ᵐ x ∂μ.toMeasure, |g x| ≤ 1) ∧ Germ.Reads f g z)}

def generators (A U : Set ℂ) :=
  Single.generators r (closure A)ᶜ ∪ readers μ (closure U)ᶜ

theorem generators_self (A U : Set ℂ) :
    ∀ y ∈ generators r A U, IsSelfAdjoint y := by
  rintro y (hy|hy)
  · exact Germ.generators_self r _ y hy
  exact Germ.generators_self r (closure U)ᶜ y (Or.inr hy)

theorem generated_in (A U : Set ℂ) :
    generated r (closure A)ᶜ (closure U)ᶜ ≤ StarAlgebra.adjoin ℝ (generators r A U) :=
  sup_le (StarAlgebra.adjoin_le fun _ h => StarAlgebra.subset_adjoin ℝ _ (Or.inl h))
    (StarAlgebra.adjoin_le fun _ h => StarAlgebra.subset_adjoin ℝ _ (Or.inr h))

private theorem no_window (A : Set ℂ) : closure (Side.window none) ⊆ (closure A)ᶜ := by
  rw [show Side.window none = ∅ from rfl,closure_empty]
  exact empty_subset _

private theorem cases_generator (hu : U ⊆ A) (hy : y ∈ generators r A U) :
    (∃ u : Planar.Patch, closure u.window ⊆ (closure A)ᶜ ∧ y = Single.update r u) ∨
      y ∈ readers μ (closure U)ᶜ := by
  rcases hy with (h|⟨u,f,hf,hb,hw,rfl⟩)|h
  · exact Or.inl h
  · exact Or.inr ⟨u,f,hf,hb,hw.trans (compl_subset_compl.mpr (closure_mono hu)),rfl⟩
  exact Or.inr h

theorem generator_left (hu : U ⊆ A) (hy : y ∈ generators r A U) :
    (tensor μ).act y 1 ∈ checks r A B U V := by
  rcases cases_generator r hu hy with ⟨u,hw,rfl⟩|⟨u,f,hf,hb,hw,rfl⟩
  · exact ⟨some u,none,.inl ⟨hw,no_window _,(update_left r u).symm⟩⟩
  refine ⟨some u,none,.inr ⟨hw,no_window _,f,fun _ => 1,hf,measurable_const,
    hb,.of_forall fun _ => by simp,?_⟩⟩
  rw [← multiply_one μ]
  exact reads_act _ _ _ _

theorem generator_right (hv : V ⊆ B) (hy : y ∈ generators r B V) :
    (tensor μ).act 1 y ∈ checks r A B U V := by
  rcases cases_generator r hv hy with ⟨u,hw,rfl⟩|⟨u,f,hf,hb,hw,rfl⟩
  · exact ⟨none,some u,.inl ⟨no_window _,hw,(update_right r u).symm⟩⟩
  refine ⟨none,some u,.inr ⟨no_window _,hw,fun _ => 1,f,measurable_const,hf,
    .of_forall fun _ => by simp,hb,?_⟩⟩
  rw [← multiply_one μ]
  exact reads_act _ _ _ _

end UniqueCFT.StripWindow.Mixed
end
