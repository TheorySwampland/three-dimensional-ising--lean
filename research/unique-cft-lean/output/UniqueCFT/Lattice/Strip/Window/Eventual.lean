module

public import UniqueCFT.Lattice.Strip.Window.FieldRatio
public import UniqueCFT.Lattice.Strip.Window.OddsPatch
public import UniqueCFT.Lattice.Strip.Window.PatchFactor

/-! Local updates need only fit for sufficiently large windows. Initial
meshes use an empty update. The limiting likelihood and every uniform
eventual bound are unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Likelihood

variable {ι Ω Ξ : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {m : MeasurableSpace Ξ} {μ : Measure Ω} {X : Ω → Ξ}
    {ν : ProbabilityMeasure (ι → Bool)} {σ : ℕ → Ω → (ι → Bool)}
    {S E F S' E' F' : ℕ → Finset ι}

def FieldRatio.change (q : FieldRatio ν μ m X σ S E F)
    (hs : S =ᶠ[atTop] S') (he : E =ᶠ[atTop] E') (hf : F =ᶠ[atTop] F') :
    FieldRatio ν μ m X σ S' E' F' where
  C := q.C
  one := q.one
  bound := by
    filter_upwards [q.bound, hs, hf] with n hn hn' hn''
    rwa [← hn', ← hn'']
  value := q.value
  measurable := q.measurable
  lower := q.lower
  upper := q.upper
  tendsto := by
    refine q.tendsto.congr' ?_ EventuallyEq.rfl
    filter_upwards [hs, he, hf] with n hn hn' hn''
    rw [hn, hn', hn'']

end Likelihood

namespace Patch

variable (p : Planar.Patch) {a : ℕ → ℝ} (ha : IsVanishingMesh a)
    {U V : ℕ → Finset PlaneSite}

/-- Use the physical reference ring once it lies in the allowed exterior. -/
def fit (U : Finset PlaneSite) (n : ℕ) : Patch U :=
  if h : p.windowSites ha n ⊆ U then
    ⟨p.coreSites ha n, p.ringSites ha n, (p.coreSites_subset ha n).trans h,
      sdiff_le_sdiff_right h⟩
  else empty U

theorem fit_sites (h : ∀ᶠ n in atTop, p.windowSites ha n ⊆ U n) :
    p.coreSites ha =ᶠ[atTop] fun n => (fit p ha (U n) n).sites := by
  filter_upwards [h] with n hn
  rw [fit, dite_eq_left hn]

theorem fit_ring (h : ∀ᶠ n in atTop, p.windowSites ha n ⊆ U n) :
    p.ringSites ha =ᶠ[atTop] fun n => (fit p ha (U n) n).ring := by
  filter_upwards [h] with n hn
  rw [fit, dite_eq_left hn]

theorem fit_outer (h : ∀ᶠ n in atTop, p.windowSites ha n ⊆ U n \ V n) :
    p.outerSites ha U =ᶠ[atTop] fun n => (fit p ha (U n \ V n) n).outer := by
  filter_upwards [fit_sites p ha h, fit_ring p ha h] with n hs he
  rw [outer, ← hs, ← he, Planar.Patch.outerSites, Planar.Patch.ringSites]
  have hc := p.coreSites_subset ha n
  ext i
  grind

end Patch

end UniqueCFT.StripWindow
end
