module

public import UniqueCFT.Lattice.PlaneReferenceField
public import UniqueCFT.Lattice.Strip.Window.OddsGerm
public import UniqueCFT.Lattice.Strip.Window.Canonical
public import UniqueCFT.Lattice.Planar.Records

/-!
# Reference laws on genuine planar update regions

No regularity of an exterior cutoff is needed beyond eventual inclusion
of each bounded disk. The bounded core and its ring use the same field
and the same coupled spin sample as the exterior.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Coupling MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StripWindow.Likelihood

variable {ν : CriticalState} {norm : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {V : ℕ → Finset PlaneSite} (r : UniqueCFT.Transfer.Realization ν norm a μ)

namespace Patch

variable (u : Patch)

theorem reference_of_ratio (hv : StripWindow.Germ.Exhausts a V) (q : u.Density r V) :
    Reference μ.toMeasure (localGerm u.window) (localGerm u.coreᶜ)
      (localGerm u.ring) (fun z => (q.value z)⁻¹) := by
  have hd (n) : Disjoint (u.coreSites r.limit.1 n)
      (u.ringSites r.limit.1 n ∪ u.outerSites r.limit.1 V n) :=
    Finset.disjoint_union_right.mpr ⟨disjoint_sdiff_self_right,
      disjoint_sdiff_self_right.mono_left (u.coreSites_subset r.limit.1 n)⟩
  have hw (n) : u.coreSites r.limit.1 n ∪ u.ringSites r.limit.1 n = u.windowSites r.limit.1 n :=
    Finset.union_sdiff_of_subset (u.coreSites_subset _ n)
  apply q.reference u.ring_outside hd _ (u.exterior_recovery r hv) (u.ring_germ r)
  simp_rw [hw]
  exact Kosaki.GermLimit.recovery (u.window_germ r)

end Patch

/-- Assemble all local updates on the same magnetic plane germ. -/
def Records.ofRatios (hv : StripWindow.Germ.Exhausts a V) (q : ∀ u : Patch, u.Density r V) :
    Records μ where
  q u z := ((q u).value z)⁻¹
  measurable u := by
    have h := (q u).measurable
    have hi : Measurable[globalGerm] (fun z => ((q u).value z)⁻¹) := measurable_inv.comp h
    exact hi.aestronglyMeasurable
  bound u := by
    have hc := zero_lt_one.trans_le (q u).one
    exact ⟨_, hc, Filter.Eventually.of_forall fun z =>
      ⟨(one_div_le_one_div_of_le ((q u).pos z) ((q u).upper z)).trans_eq (one_div _),
        (q u).inv_le z⟩⟩
  reference u := u.reference_of_ratio r hv (q u)

namespace Records

open StripWindow.Germ

/-- Every coupled scaling realization supplies all bounded local
reference densities simultaneously on the limiting magnetic field. -/
def ofRealization : Records μ :=
  ofRatios r (disks_exhaust r.limit.1) (fun u => u.disk_ratio r)

theorem ofRealization_q (u : Patch) (x : TemperedField) :
    (ofRealization r).q u x = (u.canonical_density r x)⁻¹ := rfl

/-- Each exhaustion, even on a further subsequence, gives the same
version of the limiting correction. -/
theorem ofRealization_tendsto (u : Patch) {k : ℕ → ℕ}
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop) (hv : Exhausts (a ∘ k) V) :
    TendstoInMeasure (law μ) (fun n ω =>
      (ratio (planeLaw ν) (u.coreSites (r.comp hk).limit.1 n)
        (u.ringSites (r.comp hk).limit.1 n) (u.outerSites (r.comp hk).limit.1 V n)
        (sample (r.comp hk) n ω))⁻¹) Filter.atTop ((ofRealization r).q u ∘ Prod.fst) :=
  (u.canonical_ratio_comp r hk hv).inverse_limit (fun n => (sample_law (r.comp hk) n).measurable)

/-- No choice of a realization is required as an input to existence. -/
theorem nonempty_of_limit (hμ : IsSubsequentialScalingLimit ν norm a μ) :
    Nonempty (Records μ) := by
  obtain ⟨_,_,⟨z⟩⟩ := UniqueCFT.Transfer.exists_realization hμ
  exact ⟨ofRealization z⟩

end Records
end UniqueCFT.Entropy.Planar
end
