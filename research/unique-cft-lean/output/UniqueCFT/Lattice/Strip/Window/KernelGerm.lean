module

public import UniqueCFT.Lattice.Strip.Window.Composite
public import UniqueCFT.Lattice.Transfer.Bounded

/-! The four likelihoods can be extracted from the actual magnetic
coupling. The two endpoint projections come from the same field law
at every scale, with the original lattice samples. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer Coupling

namespace Likelihood

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {A B S L R F : ℕ → Finset PlaneSite}

/-- The original plane observation on a realization of the bulk field. -/
def sample (r : UniqueCFT.Transfer.Realization ν p a μ) (n : ℕ) :=
  planeRead ∘ r.spin n

theorem sample_law (r : UniqueCFT.Transfer.Realization ν p a μ) (n : ℕ) :
    MeasurePreserving (sample r n) (law μ) (planeLaw ν).toMeasure :=
  (plane_preserving ν).comp (r.measure n)

/-- The endpoint tends to a continuum record space under projection. -/
def Traced (r : UniqueCFT.Transfer.Realization ν p a μ) (A : ℕ → Finset PlaneSite) : Prop :=
  ∃ U : Set ℂ, GermLimit (bulkMap μ) (germSpace μ U)
    (fun n => spinSpace (r.measure n) (lifted A n))

theorem Traced.of_bounded (r : UniqueCFT.Transfer.Realization ν p a μ)
    {U Γ : Set ℂ} (hu : Bornology.IsBounded U) (hc : IsClosed U)
    (hΓ : Narrow.CurveCover Γ) (hi : frontier U ⊆ Γ) (ho : Γ ⊆ U)
    (hs : Narrow.Germ.Tracks a U Γ (lifted A)) : Traced r A :=
  ⟨U, r.germ_limit hu hc hΓ hi ho hs⟩

variable {r : UniqueCFT.Transfer.Realization ν p a μ}

theorem kernel_of_germs (g : RadialGap a (lifted A) (lifted B))
    (hA : Traced r A) (hB : Traced r B) :
    AlongKernel (planeLaw ν) (law μ) (sample r) A B := by
  obtain ⟨U, hU⟩ := hA
  obtain ⟨V, hV⟩ := hB
  intro k hk
  have ht := hk.tendsto_atTop
  obtain ⟨s, c, hs, hv⟩ := (r.comp ht).tests_vanish (g.comp ht)
    (U := U) (V := V) (hU.comp ht) (hV.comp ht)
  exact ⟨s, hs, exists_kernel_limit (A := A ∘ k ∘ s) (B := B ∘ k ∘ s)
    (fun n => r.measure (k (s n))) (g := c) hv⟩

def restrict_gap {A' B' : ℕ → Finset PlaneSite} (g : RadialGap a (lifted A) (lifted B))
    (ha : ∀ n, A' n ⊆ A n) (hb : ∀ n, B' n ⊆ B n) : RadialGap a (lifted A') (lifted B') where
  center := g.center
  inner := g.inner
  outer := g.outer
  nonneg := g.nonneg
  gap := g.gap
  left := g.left.mono fun n hn i hi => hn i (Finset.image_mono planeEmbed (ha n) hi)
  right := g.right.mono fun n hn i hi => hn i (Finset.image_mono planeEmbed (hb n) hi)

theorem four_of_germs
    (g : RadialGap a (lifted (fun n => S n ∪ L n)) (lifted (fun n => R n ∪ F n)))
    (hu : Traced r (fun n => S n ∪ L n)) (hl : Traced r L)
    (hr : Traced r R) (hv : Traced r (fun n => R n ∪ F n)) :
    Extracts (fun k => Four (planeLaw ν) (law μ) (sample r ∘ k)
      (S ∘ k) (L ∘ k) (R ∘ k) (F ∘ k)) := by
  have h₁ (n) : L n ⊆ S n ∪ L n := Finset.subset_union_right
  have h₂ (n) : R n ⊆ R n ∪ F n := Finset.subset_union_left
  exact along_four (kernel_of_germs g hu hv)
    (kernel_of_germs (restrict_gap g h₁ h₂) hl hr)
    (kernel_of_germs (restrict_gap g (fun _ => Finset.Subset.refl _) h₂) hu hr)
    (kernel_of_germs (restrict_gap g h₁ (fun _ => Finset.Subset.refl _)) hl hv)

end Likelihood

end UniqueCFT.StripWindow
end
