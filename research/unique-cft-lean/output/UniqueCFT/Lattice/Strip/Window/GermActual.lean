module

public import UniqueCFT.Lattice.Strip.Window.GermExterior
public import UniqueCFT.Lattice.Strip.Window.GermVolume
public import UniqueCFT.Lattice.Strip.Window.GermRetained
public import UniqueCFT.Lattice.Strip.Window.GermMultiplier

/-! A physical strip realization from one magnetic coupling and arbitrary
exhausting finite volumes. Both update exteriors are concrete germs of
the complements of the two spatial cores. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Set Filter MeasureTheory Entropy.Kosaki Likelihood QFTModel.Ising3D
open UniqueCFT.Transfer (germSpace)
open Narrow (CurveCover)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {P₀ : ℕ → Pair} {U V : Set ℂ}

abbrev Plane (μ : FieldLaw) := Space (germSpace μ Set.univ)

variable (r : UniqueCFT.Transfer.Realization ν p a μ)
    (b : ∀ n, Buffer (P₀ n)) (hV : Exhausts a (fun n => (b n).volume))

/-- Physical plane space of the chart with two coupled lattice samples. -/
def actual : Realization P₀ ν ((Coupling.law μ).prod (Coupling.law μ)) (Plane μ) :=
  realization (hσ := r.measure) (hX := Coupling.limit_law μ) (P := germSpace μ univ)
    b (hV.limit r)

theorem actual_embed : (actual r b hV).embed = embed (Coupling.limit_law μ) (germSpace μ univ) :=
  rfl

theorem actual_copies : (actual r b hV).copies = UniqueCFT.Transfer.Copies.product r.measure :=
  rfl

abbrev exteriorSpace (μ : FieldLaw) (U V : Set ℂ) :=
  retained (germSpace μ univ) (germSpace μ Uᶜ) (germSpace μ Vᶜ)

set_option synthInstance.maxSize 512

theorem actual_unchanged
    (s : ∀ n, Patch ((b n).volume \ (P₀ n).first))
    (t : ∀ n, Patch ((b n).volume \ (P₀ n).second))
    (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V))
    (hs : ∀ᶠ n in atTop, ∀ i, i ∈ (s n).sites ↔ planarPoint (a n) i ∈ U)
    (ht : ∀ᶠ n in atTop, ∀ i, i ∈ (t n).sites ↔ planarPoint (a n) i ∈ V) :
    GermLimit (actual r b hV).embed (exteriorSpace μ U V)
      (fun n => recordSpace _ ((actual r b hV).measurable_unchanged s t n)) := by
  have h₁ : Limit r.measure (Coupling.limit_law μ) (germSpace μ Uᶜ)
      (fun n => (b n).volume \ (s n).sites) :=
    limit_of_spin r (hV.limit_compl (S := fun n => (s n).sites) r hu hs)
  have h₂ : Limit r.measure (Coupling.limit_law μ) (germSpace μ Vᶜ)
      (fun n => (b n).volume \ (t n).sites) :=
    limit_of_spin r (hV.limit_compl (S := fun n => (t n).sites) r hv ht)
  intro u x hx
  exact unchanged_limit (hσ := r.measure) (hX := Coupling.limit_law μ)
    b (hV.limit r) s t h₁ h₂ (u := u) (x := x) hx

theorem actual_multiplier {f g : TemperedField → ℝ}
    (hf : Measurable[Coupling.globalGerm] f) (hg : Measurable[Coupling.globalGerm] g)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂μ.toMeasure, |f x| ≤ C)
    (hc : ∃ C : ℝ, ∀ᵐ x ∂μ.toMeasure, |g x| ≤ C) :
    ∃ M : Plane μ →L[ℝ] Plane μ, ∀ x,
      (actual r b hV).embed (M x) =ᵐ[(Coupling.law μ).prod (Coupling.law μ)]
        fun z => (f z.1.1 * g z.2.1) * (actual r b hV).embed x z :=
  multiplier (Coupling.limit_law μ) (Coupling.localGerm_le univ) hf hg hb hc

end UniqueCFT.StripWindow.Germ
end
