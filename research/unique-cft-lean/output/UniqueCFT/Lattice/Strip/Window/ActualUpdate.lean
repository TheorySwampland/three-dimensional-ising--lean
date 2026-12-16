module

public import UniqueCFT.Lattice.Strip.Window.SideDensity
public import UniqueCFT.Lattice.Strip.Window.PairUpdate
public import UniqueCFT.Lattice.Strip.Window.GermActual

/-! Physical exterior updates for a pair of planar regions on any
exhausting volume. The limiting operator is fixed before the finite
windows and before any further reindexing of the realization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Likelihood

namespace Germ

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) (u v : Option Planar.Patch)

/-- Product of the two single-copy square-root corrections. -/
def localMultiplier : Plane μ →L[ℝ] Plane μ :=
  Classical.choose (multiplier (Coupling.limit_law μ) (Coupling.localGerm_le Set.univ)
    (Side.root_measurable r u) (Side.root_measurable r v)
    (Side.root_bound r u) (Side.root_bound r v))

theorem localMultiplier_apply (x : Plane μ) :
    let J := embed (Coupling.limit_law μ) (UniqueCFT.Transfer.germSpace μ Set.univ)
    J (localMultiplier r u v x) =ᵐ[(Coupling.law μ).prod (Coupling.law μ)]
      fun z => (Side.root r u z.1.1 * Side.root r v z.2.1) * J x z :=
  Classical.choose_spec (multiplier (Coupling.limit_law μ) (Coupling.localGerm_le Set.univ)
    (Side.root_measurable r u) (Side.root_measurable r v)
    (Side.root_bound r u) (Side.root_bound r v)) x

/-- The full local resampling operator. Taking one empty side gives a
single-copy update on the other side. -/
def localUpdate : Plane μ →L[ℝ] Plane μ :=
  (localMultiplier r u v).comp
    ((exteriorSpace μ (Side.core u) (Side.core v)).starProjection.comp (localMultiplier r u v))

variable {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {P₀ : ℕ → Pair}
    (b : ∀ n, Buffer (P₀ n)) (hV : Exhausts (a ∘ k) (fun n => (b n).volume))

theorem actual_update
    (hu : Side.Fits u (r.comp hk).limit.1 (fun n => (b n).volume \ (P₀ n).first))
    (hv : Side.Fits v (r.comp hk).limit.1 (fun n => (b n).volume \ (P₀ n).second)) :
    let L := actual (r.comp hk) b hV
    ∃ Y : ∀ n, Generator (L.Alphabet n), L.Approximates Y (localUpdate r u v) := by
  let s := fun n => Side.sites u (r.comp hk).limit.1 ((b n).volume \ (P₀ n).first) n
  let t := fun n => Side.sites v (r.comp hk).limit.1 ((b n).volume \ (P₀ n).second) n
  let L := actual (r.comp hk) b hV
  obtain ⟨q, hq⟩ := Side.version r u hk hV hu
  obtain ⟨q', hq'⟩ := Side.version r v hk hV hv
  have hm n := (sample_law (r.comp hk) n).measurable
  have hx : MeasurePreserving Prod.fst ((Coupling.law μ).prod (Coupling.law μ)) (Coupling.law μ) :=
    measurePreserving_fst
  have hy : MeasurePreserving Prod.snd ((Coupling.law μ).prod (Coupling.law μ)) (Coupling.law μ) :=
    measurePreserving_snd
  have h₁ : TendstoInMeasure ((Coupling.law μ).prod (Coupling.law μ)) (L.leftRatio s) atTop
      (fun z => q.value z.1.1) := q.pullback hx hm
  have h₂ : TendstoInMeasure ((Coupling.law μ).prod (Coupling.law μ)) (L.rightRatio t) atTop
      (fun z => q'.value z.2.1) := q'.pullback hy hm
  refine ⟨_, L.approximates_of_ratio s t q.bound q'.bound h₁ h₂
    (.of_forall fun _ => q.pos _) (.of_forall fun _ => q'.pos _)
    (actual_unchanged (r.comp hk) b hV s t (Side.cover u) (Side.cover v)
      (Side.read_core u _ hu) (Side.read_core v _ hv))
    (M := localMultiplier r u v) ?_⟩
  intro x
  filter_upwards [localMultiplier_apply r u v x] with z hz
  rw [Real.sqrt_mul (inv_nonneg.mpr (q.pos _).le), hq, hq']
  exact hz

end Germ

end UniqueCFT.StripWindow
end
