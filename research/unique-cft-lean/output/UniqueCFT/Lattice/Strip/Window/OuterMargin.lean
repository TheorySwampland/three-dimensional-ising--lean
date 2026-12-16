module

public import UniqueCFT.Lattice.Strip.Window.GermReadMargin
public import UniqueCFT.Lattice.Strip.Window.Box
public import UniqueCFT.Lattice.Planar.Cover

/-! Exterior localization only needs two admissible patches. These can
be chosen inside any disjoint nonempty open windows containing the
actual sites with a strict margin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Planar Set Filter Likelihood

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {a : ℕ → ℝ} {P : ℕ → Pair}
    {U V A B : Set ℂ}

def PatchLocalization (a : ℕ → ℝ) (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ (P : ℕ → Pair) (i j : Planar.Patch), Disjoint (closure i.window) (closure j.window) →
    ∀ U V : Set ℂ, IsOpen U → IsOpen V → closure U ⊆ i.core → closure V ⊆ j.core →
      Germ.Within a (fun n => (P n).first) U → Germ.Within a (fun n => (P n).second) V →
      Locates P Ω (M i.window) (M j.window)

theorem Locates.mono {X Y X' Y' : VonNeumannAlgebra H} (h : Locates P Ω X Y)
    (hx : X ≤ X') (hy : Y ≤ Y') : Locates P Ω X' Y' := by
  intro φ hφ b
  obtain ⟨ψ,m,hψ,hm,ho⟩ := h φ hφ b
  refine ⟨ψ,m,hψ,hm,?_⟩
  intro T hT k hk
  obtain ⟨τ,hτ,r,d,s,hw,u,hr,hd,hs⟩ := ho T hT k hk
  exact ⟨τ,hτ,r,d,s,hw,fun n => (u n).enlarge hx hy,hr,hd,hs⟩

theorem PatchLocalization.locates (h : PatchLocalization a Ω M) (hm : Monotone M)
    (ha : IsOpen A) (hb : IsOpen B) (hne : A.Nonempty) (hne' : B.Nonempty)
    (hab : Disjoint A B) (hu : IsOpen U) (hv : IsOpen V)
    (hu' : Bornology.IsBounded U) (hv' : Bornology.IsBounded V)
    (hi : closure U ⊆ A) (hj : closure V ⊆ B)
    (hp : Germ.Within a (fun n => (P n).first) U)
    (hq : Germ.Within a (fun n => (P n).second) V) :
    Locates P Ω (M A) (M B) := by
  obtain ⟨i,hi',hi⟩ := Planar.Patch.covers_compact ha hne hi hu'.isCompact_closure
  obtain ⟨j,hj',hj⟩ := Planar.Patch.covers_compact hb hne' hj hv'.isCompact_closure
  exact (h P i j (hab.mono hi' hj') U V hu hv hi hj hp hq).mono
    (hm (subset_closure.trans hi')) (hm (subset_closure.trans hj'))

/-- A further pair of cores may surround the observed sets. The
localization argument may start on an extraction on which all the
geometric inclusions hold at every index. -/
theorem PatchLocalization.of_patch
    (h : ∀ k : ℕ → ℕ, StrictMono k → ∀ (P : ℕ → Pair) (i j : Planar.Patch),
      Disjoint (closure i.window) (closure j.window) → ∀ u v : Planar.Patch,
      closure u.window ⊆ i.core → closure v.window ⊆ j.core →
      ∀ A B : Set ℂ, IsOpen A → IsOpen B → closure A ⊆ u.core → closure B ⊆ v.core →
      (∀ n, ∀ x ∈ (P n).first, planarPoint (a (k n)) x ∈ A) →
      (∀ n, ∀ x ∈ (P n).second, planarPoint (a (k n)) x ∈ B) →
      Locates P Ω (M i.window) (M j.window)) : PatchLocalization a Ω M := by
  intro P i j hd A B ha hb hi hj hp hq
  obtain ⟨u,hu,hu'⟩ := Planar.Patch.covers_compact i.open_core i.nonempty hi
    (i.bounded_core.subset (subset_closure.trans hi)).isCompact_closure
  obtain ⟨v,hv,hv'⟩ := Planar.Patch.covers_compact j.open_core j.nonempty hj
    (j.bounded_core.subset (subset_closure.trans hj)).isCompact_closure
  intro φ hφ b
  obtain ⟨ψ,hψ,he⟩ := extraction_of_frequently_atTop
    (hφ.tendsto_atTop.eventually (hp.and hq)).frequently
  have ht := h _ (hφ.comp hψ) (P ∘ φ ∘ ψ) i j hd u v hu hv A B ha hb hu' hv'
    (fun n => (he n).1) (fun n => (he n).2)
  obtain ⟨k,m,hk,hm,ho⟩ := ht id strictMono_id (b ∘ ψ)
  exact ⟨ψ ∘ k,m,hψ.comp hk,hm,ho⟩

end UniqueCFT.StripWindow
end
