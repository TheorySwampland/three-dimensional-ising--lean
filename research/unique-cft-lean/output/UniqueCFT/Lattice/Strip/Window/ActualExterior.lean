module

public import UniqueCFT.Lattice.Strip.Window.ActualUpdate
public import UniqueCFT.Lattice.Strip.Window.GermReadSide

/-! The operators against which outer test limits commute are fixed on the
two-copy continuum space. Only their finite representatives depend on the
observed windows, exhaustion and subsequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D

namespace Germ

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)

def Reads (f g : TemperedField → ℝ) (y : Plane μ →L[ℝ] Plane μ) : Prop :=
  let J := embed (Coupling.limit_law μ) (UniqueCFT.Transfer.germSpace μ Set.univ)
  ∀ x, J (y x) =ᵐ[(Coupling.law μ).prod (Coupling.law μ)]
    fun z => (f z.1.1 * g z.2.1) * J x z

/-- A one-sided operation is obtained by using the empty patch on the
other side and the constant multiplier one there. -/
def exteriorGenerators (A B : Set ℂ) : Set (Plane μ →L[ℝ] Plane μ) :=
  {y | ∃ u v : Option Planar.Patch, Disjoint (Side.window u) A ∧ Disjoint (Side.window v) B ∧
    (y = localUpdate r u v ∨ ∃ f g : TemperedField → ℝ,
      Measurable[Coupling.localGerm (Side.window u)] f ∧
      Measurable[Coupling.localGerm (Side.window v)] g ∧
      (∀ᵐ x ∂μ.toMeasure, |f x| ≤ 1) ∧ (∀ᵐ x ∂μ.toMeasure, |g x| ≤ 1) ∧ Reads f g y)}

variable {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {P₀ : ℕ → Pair}
    (b : ∀ n, Buffer (P₀ n)) (hV : Exhausts (a ∘ k) (fun n => (b n).volume))
    {A B : Set ℂ}

theorem actual_exterior_words
    (ha : Within (a ∘ k) (fun n => (P₀ n).first) A)
    (hb : Within (a ∘ k) (fun n => (P₀ n).second) B) :
    Kosaki.ExteriorWords (actual (r.comp hk) b hV).compare (exteriorGenerators r A B) := by
  apply Realization.exterior_words
  rintro y ⟨u, v, hu, hv, h⟩
  have hu' := Side.fits_of_disjoint u (r.comp hk).limit.1 hV ha hu
  have hv' := Side.fits_of_disjoint v (r.comp hk).limit.1 hV hb hv
  rcases h with rfl | ⟨f, g, hf, hg, hfb, hgb, hy⟩
  · exact actual_update r u v hk b hV hu' hv'
  · exact actual_multiply_side (r.comp hk) b hV u v hu' hv' hf hg hfb hgb hy

end Germ


end UniqueCFT.StripWindow
end
