module

public import UniqueCFT.Lattice.Curve.Straighten
public import UniqueCFT.Lattice.Curve.Separator

/-! Turning a finite family of transverse contour crossings into the
open-neighborhood data required by the disk comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric Narrow Geometry.Kelvin Filter
open scoped Topology

theorem separator_of_frontier {X : Type*} [Finite X] {P B U V Γ : Set ℂ}
    {p : X → ℂ} {s : ℂ → ℝ} (hs : Continuous s)
    (hu : ∀ z ∈ closure U, 0 < s z) (hv : ∀ z ∈ closure V, s z < 0)
    (hg : CurveCover Γ) (hp : Function.Injective p)
    (hc : ∀ i, p i ∉ closure (P ∪ U ∪ V))
    (hd : ∀ i, ∃ n : ℂ, ∃ hn : ConvexAt B (p i) n, ∃ j : Bool,
      ∀ᶠ z in 𝓝 (p i), z ∈ frontier B →
        SameSign (s z) (orientSide j (rotation (straight n hn.unit) (z-p i)).re))
    (hw : ∀ z ∈ closure B, s z = 0 →
      z ∈ interior (P ∪ (U ∪ B) ∪ Γ) ∨ ∃ i, z = p i) :
    Nonempty (Separator P B U V) := by
  classical
  let := Fintype.ofFinite X
  let e := (Fintype.equivFin X).symm
  choose n hn j hj using hd
  let g := fun i z => orientSide (j i) (rotation (straight (n i) (hn i).unit) (z-p i)).re
  have hcont (i : X) : Continuous (g i) := by
    have ht := Complex.continuous_re.comp ((rotation (straight (n i) (hn i).unit)).continuous.comp
      (continuous_id.sub (continuous_const (y := p i))))
    unfold g orientSide
    split
    · exact ht
    exact ht.neg
  let S := (closure U ∪ closure V) ∪ frontier B
  have hf (i : X) : ∀ᶠ z in 𝓝 (p i), z ∈ S → SameSign (s z) (g i z) := by
    filter_upwards [hj i,isClosed_closure.isOpen_compl.eventually_mem (hc i)] with z hz he
    rintro ((hU|hV)|hB)
    · exact False.elim (he (closure_mono (subset_union_right.trans subset_union_left) hU))
    · exact False.elim (he (closure_mono subset_union_right hV))
    exact hz hB
  obtain ⟨F,hF,he,hi⟩ := straighten hs hp hcont hf Finset.univ
  refine ⟨Fintype.card X,F,hF,fun z hz => (he z (.inl (.inl hz))).1.mp (hu z hz),
    fun z hz => (he z (.inl (.inr hz))).2.mp (hv z hz),Γ,hg,p ∘ e,n ∘ e,
    hp.comp e.injective,fun i => hn (e i),fun i => hc (e i),?_,?_⟩
  · intro i
    refine ⟨j (e i),?_⟩
    filter_upwards [hi (e i) (Finset.mem_univ _)] with z hz
    rw [hz]
    exact ⟨Iff.rfl,Iff.rfl⟩
  intro z hz hzero
  by_cases ht : z ∈ interior (P ∪ (U ∪ B) ∪ Γ)
  · exact .inl ht
  have hB : z ∈ frontier B := ⟨hz,fun h => ht (interior_mono
    ((subset_union_right.trans subset_union_right).trans subset_union_left) h)⟩
  obtain ⟨i,he'⟩ := (hw z hz ((he z (.inr hB)).symm.at_zero hzero)).resolve_left ht
  exact .inr ⟨e.symm i,by rw [Function.comp_apply,e.apply_symm_apply,he']⟩

end UniqueCFT.Entropy.Sweep.Curve
end
