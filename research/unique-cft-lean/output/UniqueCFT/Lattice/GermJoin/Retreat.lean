module

public import UniqueCFT.Lattice.GermJoin.Trim
public import UniqueCFT.Lattice.Transfer.Bounded

/-!
# Exhaustion of a magnetic germ after deleting a thin set

The trimming curve need not lie in the original region and the retained
sets need not be nested. Each retained region is put on exactly the same
spin coupling as the original region.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer.Realization

open MeasureTheory Filter Metric Bornology Entropy.Kosaki Narrow.Germ
open Narrow (CurveCover)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a δ : ℕ → ℝ} {μ : FieldLaw}
    {U Γ : Set ℂ} {A : ℕ → Set ℂ}

theorem germ_join_of_retreat (r : Realization ν p a μ)
    (hU : IsBounded U) (hc : IsClosed U) (hb : CurveCover (frontier U))
    (hΓ : CurveCover Γ) (hδ : IsVanishingMesh δ)
    (hsub : ∀ k, A k ⊆ U) (hclosed : ∀ k, IsClosed (A k))
    (hfront : ∀ k, CurveCover (frontier (A k)))
    (htrim : ∀ k, U \ A k ⊆ thickening (δ k) Γ) :
    (⨆ k, germSpace μ (A k)).topologicalClosure = germSpace μ U := by
  have ha := r.limit.1
  have hA k := hU.subset (hsub k)
  let S (n : ℕ) := planeRecord hU (ha.1 n)
  let T (k n : ℕ) := planeRecord (hA k) (ha.1 n)
  have ht : ThinRetreat a δ Γ S T := by
    intro k
    filter_upwards with n
    constructor
    · intro x hx
      obtain ⟨he, hp⟩ := (mem_planeRecord (hA k) (ha.1 n)).mp hx
      exact (mem_planeRecord hU (ha.1 n)).mpr ⟨he, hsub k hp⟩
    · intro x hx
      obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨he, hp⟩ := (mem_planeRecord hU (ha.1 n)).mp hx
      exact ⟨he, htrim k ⟨hp, fun h => hn ((mem_planeRecord (hA k) (ha.1 n)).mpr ⟨he, h⟩)⟩⟩
  have h₀ : GermLimit (bulkMap μ) (germSpace μ U) (fun n => spinSpace (r.measure n) (S n)) :=
    r.germ_limit hU hc hb (Set.Subset.refl _) hc.frontier_subset
      (tracks_planeRecord hU ha _)
  refine h₀.generated (N := fun k => germSpace μ (A k))
    (L := fun k n => spinSpace (r.measure n) (T k n)) (r.dense_remote Γ)
    (trim_approximation ha hδ r.measure hΓ ht) ?_ ?_
  · exact fun k => lpMeas_mono _ (Coupling.localGerm_mono (hsub k))
  · exact fun k => r.germ_limit (hA k) (hclosed k) (hfront k)
      (Set.Subset.refl _) (hclosed k).frontier_subset (tracks_planeRecord (hA k) ha _)

end UniqueCFT.Transfer.Realization

end
