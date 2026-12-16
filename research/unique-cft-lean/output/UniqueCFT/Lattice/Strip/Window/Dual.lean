module

public import UniqueCFT.Lattice.Strip.Window.Dual.Corner
public import UniqueCFT.Lattice.Strip.Window.Dual.Lift
public import UniqueCFT.Entropy.Kosaki.Tensor.Commutation
public import UniqueCFT.Entropy.Kosaki.TensorUniform

/-! Exterior tests localize a weak limit on the two independent magnetic
samples. The limit can be approximated strongly together with its
adjoint by uniformly bounded finite sums of local tensor words. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy QFTModel.Ising3D Interior

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {A B : Set ℂ} {u v : Planar.Patch}

theorem Interior.real_dual (r : UniqueCFT.Transfer.Realization ν p a μ)
    (hA : closure A ⊆ u.core) :
    (Single.Generated r (closure A)ᶜ :
      Set (Single.Plane μ →L[ℝ] Single.Plane μ)).centralizer ⊆ realStage r u := by
  intro y hy
  let D := Planar.Records.ofRealization r
  let F := magnetic μ
  have hc := F.complexify_commutes hy
  have ht : F.complexify y ∈ (D.net (closure A)ᶜ).commutant :=
    VonNeumannAlgebra.mem_commutant_iff.mpr fun z hz =>
      VonNeumannAlgebra.mem_commutant_iff.mp hc z (net_le r _ hz)
  exact ⟨_, D.dual (ν := ν) r.limit u hA ht, F.complexify_lift y⟩

namespace Germ

variable {r : UniqueCFT.Transfer.Realization ν p a μ} {x : Plane μ →L[ℝ] Plane μ}

/-- The real spatial tensor product contains the commutant of all
exterior generators. Each core can be chosen with an arbitrary margin. -/
theorem exterior_centralizer (hA : closure A ⊆ u.core) (hB : closure B ⊆ v.core)
    (hx : x ∈ (exteriorGenerators r A B).centralizer) :
    x ∈ (Set.image2 (tensor μ).act
      (realStage r u : Set (Single.Plane μ →L[ℝ] Single.Plane μ))
      (realStage r v : Set (Single.Plane μ →L[ℝ] Single.Plane μ))).centralizer.centralizer :=
  (tensor μ).centralizer (realCorner r u) (realCorner r v)
    (fun y hy => exterior_left hx y (Set.centralizer_subset (real_dual r hA) hy))
    (fun y hy => exterior_right hx y (Set.centralizer_subset (real_dual r hB) hy))

theorem exterior_uniform (hA : closure A ⊆ u.core) (hB : closure B ⊆ v.core)
    (hx : x ∈ (exteriorGenerators r A B).centralizer)
    (w : Finset (Plane μ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (b c : Fin n → Single.Plane μ →L[ℝ] Single.Plane μ),
      (∀ i, b i ∈ realStage r u) ∧ (∀ i, c i ∈ realStage r v) ∧
      ‖∑ i, (tensor μ).act (b i) (c i)‖ ≤ ‖x‖ + 1 ∧ ∀ z ∈ w,
        dist (x z) ((∑ i, (tensor μ).act (b i) (c i)) z) < ε ∧
        dist (star x z) (star (∑ i, (tensor μ).act (b i) (c i)) z) < ε :=
  (tensor μ).exists_uniform (exterior_centralizer hA hB hx) w hε

end Germ
end UniqueCFT.StripWindow
end
