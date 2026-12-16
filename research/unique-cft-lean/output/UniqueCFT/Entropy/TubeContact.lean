module

public import UniqueCFT.Entropy.TubeDerivative
import Mathlib.Tactic.Ring

/-! The straight-sweep contact rate. The half-infinite arm is taken first,
while the other arm is still a finite region. No entropy of an infinite
set of sites occurs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Filter
open scoped Topology
variable {S : Finset Site → ℝ} {b r : ℝ}

/-- Diameter times the rooted increment, less the entropy per unit length
of the uncapped rectangle. -/
def contactRate (S : Finset Site → ℝ) (r : ℝ) : ℝ :=
  2 * r * rootMean S r - stripRate S (2 * r)

/-- The measurable first variations and all finite-arm bounds hold at
the same radius. This collects conclusions of the lattice calculation. -/
structure StraightSweep (S : Finset Site → ℝ) (r : ℝ) : Prop where
  disk : HasDerivAt (diskCost S) (2 * Real.pi * r * rootMean S r) r
  tube : HasDerivWithinAt (cost S r) (2 * r * rootMean S r) (Ici 0) 0
  nonneg : 0 ≤ contactRate S r
  excess_bounds : ∀ u, 0 ≤ u → 0 ≤ excess S r u ∧ excess S r u ≤ u * contactRate S r
  contact_bounds : ∀ u v, 0 ≤ u → 0 ≤ v →
    0 ≤ contact S r u v ∧ contact S r u v ≤ min u v * contactRate S r
  long_arm : ∀ u, 0 ≤ u → Tendsto (contact S r u) atTop (𝓝 (excess S r u))
  short_arm : Tendsto (fun u => excess S r u / u) (𝓝[>] 0) (𝓝 (contactRate S r))

theorem straightSweep_of_continuousAt (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hb : SiteBound S b) (hr : 0 < r) (hc : ContinuousAt (rootMean S) r) :
    StraightSweep S r := by
  have hd := diskCost_hasDerivAt h hs hb hr hc
  have ht := cost_hasDerivWithinAt h hs hb hr hc
  have he : contactRate S r = 2 * r * rootMean S r - lineRate S r := by
    rw [contactRate, stripRate_eq_lineRate h hs hp hb hr.le]
  refine ⟨hd,ht,?_,?_,?_,fun _ hu => tendsto_contact h hs hp r hu,?_⟩
  · rw [he]
    exact rate_gap_nonneg h hs hp ht
  · intro u hu
    rw [he]
    exact ⟨excess_nonneg h hs hp r hu, excess_le h hs hp ht hu⟩
  · intro u v hu hv
    rw [he]
    exact ⟨contact_nonneg h hs r hu hv, contact_le_min h hs hp ht hu hv⟩
  · rw [he]
    exact tendsto_excess_div ht

/-- There are at most countably many exceptional positive radii. -/
theorem countable_not_straightSweep (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hb : SiteBound S b) :
    {r | 0 < r ∧ ¬StraightSweep S r}.Countable := by
  apply (rootMean_antitone h hb).countable_not_continuousAt.mono
  rintro x ⟨hx,hn⟩ hc
  exact hn (straightSweep_of_continuousAt h hs hp hb hx hc)

theorem ae_straightSweep (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hb : SiteBound S b) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), StraightSweep S r := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_continuousAt_rootMean h hb] with r hc hr
  exact straightSweep_of_continuousAt h hs hp hb hr hc

namespace StraightSweep

theorem contactRate_eq (h : StraightSweep S r) :
    contactRate S r = deriv (diskCost S) r / Real.pi - stripRate S (2 * r) := by
  rw [contactRate, h.disk.deriv]
  exact congrArg (· - stripRate S (2 * r)) ((eq_div_iff Real.pi_ne_zero).mpr (by ring))

theorem disk_deriv_eq (h : StraightSweep S r) :
    deriv (diskCost S) r = Real.pi * (contactRate S r + stripRate S (2 * r)) := by
  rw [h.disk.deriv, contactRate]
  ring

/-- The order of the two limits is part of this statement. -/
theorem iterated_rate (h : StraightSweep S r) :
    Tendsto (fun u => limUnder atTop (fun v => contact S r u v / u))
      (𝓝[>] 0) (𝓝 (contactRate S r)) := by
  refine h.short_arm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact ((h.long_arm u (le_of_lt hu)).div_const u).limUnder_eq.symm

/-- Supremal finite-arm slope after sending the other arm to infinity. -/
theorem isLUB_rate (h : StraightSweep S r) :
    IsLUB ((fun u => excess S r u / u) '' Ioi 0) (contactRate S r) := by
  constructor
  · rintro _ ⟨u,hu,rfl⟩
    rw [div_le_iff₀ (show 0 < u from hu), mul_comm]
    exact (h.excess_bounds u (le_of_lt hu)).2
  · intro c hc
    apply le_of_tendsto h.short_arm
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hc (mem_image_of_mem _ hu)

theorem sSup_rate (h : StraightSweep S r) :
    sSup ((fun u => excess S r u / u) '' Ioi 0) = contactRate S r :=
  h.isLUB_rate.csSup_eq (nonempty_Ioi.image _)

end StraightSweep
end UniqueCFT.Entropy.Sweep
end
