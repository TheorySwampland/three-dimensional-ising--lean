module

public import UniqueCFT.Lattice.Strip.Window.Mixed.Checks
public import UniqueCFT.Lattice.Planar.Mixed.DualStage

/-! The exterior generators localize both real tensor slices to
the two prescribed physical stages. Classical measurements and
quantum resamplings use their respective support restrictions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Planar Kosaki QFTModel.Ising3D Interior
open Narrow (CurveCover)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {A B : Set ℂ} {u v : Planar.Patch}

theorem real_dual (hA : closure A ⊆ u.window) :
    (StarAlgebra.adjoin ℝ (generators r A u.core) :
      Set (Single.Plane μ →L[ℝ] Single.Plane μ)).centralizer ⊆ realStage r u := by
  intro y hy
  let D := Records.ofRealization r
  let F := magnetic μ
  have hg : y ∈ (generated r (closure A)ᶜ (closure u.core)ᶜ :
      Set (Single.Plane μ →L[ℝ] Single.Plane μ)).centralizer :=
    fun x hx => hy x (generated_in r _ _ hx)
  have he := F.complexify_commutes hg
  have hc : CurveCover (frontier (closure u.core)ᶜ) := by
    rw [frontier_compl]
    exact u.core_cover.mono frontier_closure_subset
  have hh := mixed_hull (U := (closure A)ᶜ) r isClosed_closure.isOpen_compl hc
  have ht : F.complexify y ∈ (D.mixed (closure A)ᶜ (closure u.core)ᶜ).commutant :=
    VonNeumannAlgebra.mem_commutant_iff.mpr fun z hz =>
      VonNeumannAlgebra.mem_commutant_iff.mp he z (hh hz)
  exact ⟨_,D.dual_mixed_stage (ν := ν) r.limit u hA ht,F.complexify_lift y⟩

theorem checks_centralizer (hu : u.core ⊆ A) (hv : v.core ⊆ B)
    (hA : closure A ⊆ u.window) (hB : closure B ⊆ v.window)
    {x : Germ.Plane μ →L[ℝ] Germ.Plane μ}
    (hx : x ∈ (checks r A B u.core v.core).centralizer) :
    x ∈ (Set.image2 (Germ.tensor μ).act
      (realStage r u : Set (Single.Plane μ →L[ℝ] Single.Plane μ))
      (realStage r v : Set (Single.Plane μ →L[ℝ] Single.Plane μ))).centralizer.centralizer := by
  apply (Germ.tensor μ).centralizer (realCorner r u) (realCorner r v)
  · intro y hy
    apply (Germ.tensor μ).bicommutant_left (generators_self r A u.core)
      (fun _ hm => hx _ (generator_left r hu hm))
    exact Set.centralizer_subset (real_dual r hA) hy
  intro y hy
  apply (Germ.tensor μ).bicommutant_right (generators_self r B v.core)
    (fun _ hm => hx _ (generator_right r hv hm))
  exact Set.centralizer_subset (real_dual r hB) hy

end UniqueCFT.StripWindow.Mixed
end
