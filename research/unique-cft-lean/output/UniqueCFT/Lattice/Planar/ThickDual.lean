module

public import UniqueCFT.Entropy.TypeI.Annulus
public import UniqueCFT.Lattice.Planar.Dual
import UniqueCFT.Lattice.Planar.Curve
import Mathlib.Topology.Connected.Clopen

/-!
# Thick duality on the time-zero plane

The compact part of a closed outer window outside an open inner
window fits in a single corrected patch. Its exterior is generated
inside the inner window and outside the closed outer window. The
argument permits disconnected patches and an unbounded ambient set.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open Coupling Set Metric PulseWord.Algebra Narrow
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)

include hμ

theorem exterior_cover {U V : Set ℂ} (hu : IsOpen U) :
    D.net (closure (closure V \ U))ᶜ ≤ join (D.net U) (D.net V).commutant := by
  apply D.net_le_of_curve (locallyGenerated (ν := ν) hμ) CurveCover.empty
  intro z hz
  by_cases hi : z ∈ U
  · obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp hu z hi
    exact ⟨d,hd,(D.isotone hs).trans (le_join_left _ _)⟩
  have he : z ∈ (closure V)ᶜ := fun h => hz.1 (subset_closure ⟨h,hi⟩)
  obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z he
  have hv : Disjoint (ball z d) V :=
    Set.disjoint_left.mpr fun _ hx hy => hs hx (subset_closure hy)
  have hl := D.planarLocal (D.split (ν := ν) hμ) hμ
  exact ⟨d,hd,le_trans (hl.locality hv) (le_join_right _ _)⟩

/-- The only compact set that needs to fit is the collar itself. -/
theorem collar_dual {U V A : Set ℂ} (hu : IsOpen U) (ha : IsOpen A)
    (hne : A.Nonempty) (hc : IsCompact (closure V \ U)) (hs : closure V \ U ⊆ A) :
    (D.net A).commutant ≤ join (D.net U) (D.net V).commutant := by
  obtain ⟨i,hi,h⟩ := Patch.covers_compact ha hne hs hc
  have ht : (D.net (closure (closure V \ U))ᶜ).commutant ≤ D.net A :=
    (D.dual (ν := ν) hμ i (by rwa [hc.isClosed.closure_eq])).trans
      (D.system.stage_le (i := i) hi)
  have hd := anti ht
  rw [VonNeumannAlgebra.commutant_commutant] at hd
  exact hd.trans (D.exterior_cover (ν := ν) hμ hu)

theorem thickDual : TypeI.ThickDual D.net := by
  intro A K U W V ho hk hu hw hv
  rcases A.eq_empty_or_nonempty with he | ha
  · have hsub : V ⊆ A \ closure K := hv.subset.trans (by rw [he]; exact empty_subset _)
    exact (anti (D.isotone hsub)).trans (le_join_right _ _)
  have hki : closure K ⊆ A := hk.sub.trans (hu.subset.trans (hw.subset.trans hv.subset))
  have hne : (A \ closure K).Nonempty := by
    by_contra hn
    have he : closure K = A := Subset.antisymm hki fun z hz =>
      by_contra fun h => hn ⟨z,hz,h⟩
    have hc : IsClopen (closure K) := ⟨isClosed_closure,he.symm ▸ ho⟩
    exact hk.compact.ne_univ (hc.eq_univ (he.symm ▸ ha))
  apply D.collar_dual (ν := ν) hμ hu.isOpen (ho.sdiff isClosed_closure) hne
  · exact hv.compact.diff hu.isOpen
  exact fun _ h => ⟨hv.sub h.1,fun hk' => h.2 (hk.sub hk')⟩

end UniqueCFT.Entropy.Planar.Records
end
