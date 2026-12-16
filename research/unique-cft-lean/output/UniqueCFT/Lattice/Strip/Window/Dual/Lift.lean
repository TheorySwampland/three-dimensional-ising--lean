module

public import UniqueCFT.Lattice.Strip.Window.Dual.Update
public import UniqueCFT.Entropy.Kosaki.Tensor.Slice

/-! Exterior generator tests on the two magnetic samples imply all
one-sided commutant tests from the open exterior of each window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Entropy Entropy.Kosaki QFTModel.Ising3D MeasureTheory Filter
open UniqueCFT.Transfer (germSpace)
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)

variable {A B : Set ℂ}

private theorem outside {U V : Set ℂ} (h : closure U ⊆ (closure V)ᶜ) : Disjoint U V :=
  Set.disjoint_left.mpr fun _ hu hv => h (subset_closure hu) (subset_closure hv)

theorem generator_left {y : Single.Plane μ →L[ℝ] Single.Plane μ}
    (hy : y ∈ Single.generators r (closure A)ᶜ) :
    (tensor μ).act y 1 ∈ exteriorGenerators r A B := by
  rcases hy with ⟨u,hu,rfl⟩ | ⟨u,f,hf,hb,hu,rfl⟩
  · exact ⟨some u,none,outside hu,Set.empty_disjoint _,Or.inl (update_left r u).symm⟩
  refine ⟨some u,none,outside hu,Set.empty_disjoint _,Or.inr ⟨f,fun _ => 1,hf,measurable_const,
    hb,.of_forall fun _ => by simp,?_⟩⟩
  rw [← multiply_one μ]
  exact reads_act _ _ _ _

theorem generator_right {y : Single.Plane μ →L[ℝ] Single.Plane μ}
    (hy : y ∈ Single.generators r (closure B)ᶜ) :
    (tensor μ).act 1 y ∈ exteriorGenerators r A B := by
  rcases hy with ⟨u,hu,rfl⟩ | ⟨u,f,hf,hb,hu,rfl⟩
  · exact ⟨none,some u,Set.empty_disjoint _,outside hu,Or.inl (update_right r u).symm⟩
  refine ⟨none,some u,Set.empty_disjoint _,outside hu,Or.inr ⟨fun _ => 1,f,measurable_const,hf,
    .of_forall fun _ => by simp,hb,?_⟩⟩
  rw [← multiply_one μ]
  exact reads_act _ _ _ _

variable {r} {x : Plane μ →L[ℝ] Plane μ}

theorem exterior_left (hx : x ∈ (exteriorGenerators r A B).centralizer) :
    ∀ y ∈ (Single.Generated r (closure A)ᶜ : Set (Single.Plane μ →L[ℝ] Single.Plane μ)).centralizer.centralizer,
      (tensor μ).act y 1 * x = x * (tensor μ).act y 1 :=
  fun _ hy => (tensor μ).bicommutant_left (generators_self r _)
    (fun _ hm => hx _ (generator_left r hm)) hy

theorem exterior_right (hx : x ∈ (exteriorGenerators r A B).centralizer) :
    ∀ y ∈ (Single.Generated r (closure B)ᶜ : Set (Single.Plane μ →L[ℝ] Single.Plane μ)).centralizer.centralizer,
      (tensor μ).act 1 y * x = x * (tensor μ).act 1 y :=
  fun _ hy => (tensor μ).bicommutant_right (generators_self r _)
    (fun _ hm => hx _ (generator_right r hm)) hy

theorem exterior_generated_left (hx : x ∈ (exteriorGenerators r A B).centralizer) :
    ∀ y ∈ Single.Generated r (closure A)ᶜ, (tensor μ).act y 1 * x = x * (tensor μ).act y 1 :=
  fun _ hy => exterior_left hx _ (Set.subset_centralizer_centralizer hy)

theorem exterior_generated_right (hx : x ∈ (exteriorGenerators r A B).centralizer) :
    ∀ y ∈ Single.Generated r (closure B)ᶜ, (tensor μ).act 1 y * x = x * (tensor μ).act 1 y :=
  fun _ hy => exterior_right hx _ (Set.subset_centralizer_centralizer hy)

end UniqueCFT.StripWindow.Germ
end

