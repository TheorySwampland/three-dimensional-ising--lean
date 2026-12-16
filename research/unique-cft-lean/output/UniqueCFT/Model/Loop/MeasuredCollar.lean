module

public import UniqueCFT.Model.Loop.MeasuredPatch
public import UniqueCFT.Model.Loop.MixedExterior

/-! Enlarge one of two separated mixed regions. The enclosing
measurement records only the collar of the patch, so the resulting
region is again a disjoint quantum and classical pair. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Sweep Entropy.Pulse Spectrum PulseWord.Algebra
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Filter Real

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {A B L P V Y : Set ℂ}

theorem measured_closure (u : Planar.Patch) :
    closure (u.core ∪ (u.window \ closure u.core)) = closure u.window := by
  refine Subset.antisymm (closure_mono (union_subset u.inside sdiff_subset))
    (closure_minimal ?_ isClosed_closure)
  intro z hz
  by_cases hc : z ∈ closure u.core
  · exact closure_mono subset_union_left hc
  exact subset_closure (.inr ⟨hz,hc⟩)

theorem measured_enlarge
    (hA : IsOpen A) (hL : IsOpen L) (ha : Bornology.IsBounded (A ∪ L))
    (hc : Narrow.CurveCover (frontier L)) (h₁ : Disjoint A L)
    (hB : IsOpen B) (hb : Bornology.IsBounded (B ∪ P))
    (hcb : Narrow.CurveCover (frontier B)) (h₂ : Disjoint B P)
    (hn : (B ∪ P).Nonempty) (hd : Disjoint (closure (A ∪ L)) (closure (B ∪ P)))
    (he : mixed hμ hR B P = (mixed hμ hR (closure (B ∪ P))ᶜ P).commutant)
    {x : ℝ} (hx : mutualInfo (vacuum R) (mixed hμ hR A L) (mixed hμ hR B P) < x) :
    ∃ u : Planar.Patch, B ⊆ u.core ∧ closure (B ∪ P) ⊆ u.window ∧
      Disjoint (closure (A ∪ L)) (closure u.window) ∧
      FiniteInfo (vacuum R) (mixed hμ hR A L) (mixed hμ hR u.core (u.window \ closure u.core)) ∧
      mutualInfo (vacuum R) (mixed hμ hR A L) (mixed hμ hR u.core (u.window \ closure u.core)) < x := by
  obtain ⟨Z,V,hZ,_,hz,hsep,hV,hv,hf,hcost⟩ :=
    mixed_outside_for_mixed hμ hR hA hL ha hc h₁ hb hd he x hx
  obtain ⟨u,hu,hp,hw,ht⟩ :=
    Planar.Patch.mixed_cover hB hcb h₂ hZ (hn.mono (subset_closure.trans hz)) hz hb
  have hv' : Disjoint u.window V :=
    disjoint_left.mpr fun _ h₃ h₄ => hv h₄ (subset_closure (ht (subset_closure h₃)))
  have hi : mixed hμ hR u.core (u.window \ closure u.core) ≤ (mixed hμ hR V P).commutant :=
    (show mixed hμ hR u.core (u.window \ closure u.core) ≤ mixed hμ hR u.core u.window from
      join_mono le_rfl (represent_mono _ (Planar.diagonal_mono μ sdiff_subset))).trans
      (measured_patch_dual hμ hR u hV hp hv')
  have hΩ := (vacuum_information R).unit
  exact ⟨u,hu,hw,hsep.mono_right (ht.trans subset_closure),hf.mono hΩ le_rfl hi,
    (hf.mutual_mono hΩ hi).trans_lt hcost⟩

end UniqueCFT.GNS
end
