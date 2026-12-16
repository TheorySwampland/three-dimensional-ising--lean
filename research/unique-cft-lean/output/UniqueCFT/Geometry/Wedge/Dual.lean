module

public import UniqueCFT.Geometry.Wedge.Translation

/-!
# Wedge duality by spacelike approximation

The hypothesis at nonzero tilt is a planar statement. The conclusion
is exact Haag duality at the limiting null cut.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Filter Set
open scoped Topology

theorem isOpen_shifted {S : Set Point} (h : IsOpen S) (a : Point) :
    IsOpen (shifted a S) := h.preimage (continuous_id.add continuous_const)

theorem tendsto_shifts {ι : Type*} {l : Filter ι} {t e : ι → ℝ} (L M : ℝ)
    (ht : Tendsto t l (𝓝 0)) (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun i => upperShift L M (t i) (e i)) l (𝓝 0) ∧
    Tendsto (fun i => lowerShift L M (t i) (e i)) l (𝓝 0) := by
  have hs : Tendsto (fun i => 2 * M * t i) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * M)).mul ht
  have hr : Tendsto (fun i => rise L M (t i) (e i)) l (𝓝 0) := by
    simpa [rise] using he.add ((tendsto_const_nhds (x := 1 + L^2)).mul hs)
  have hz : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0) := tendsto_const_nhds
  refine ⟨hz.prodMk_nhds (hz.prodMk_nhds hr), ?_⟩
  have hm := hs.neg.prodMk_nhds (hz.prodMk_nhds hr.neg)
  rw [neg_zero] at hm
  exact hm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The net commutes on open spacelike separated regions. -/
def Local (N : Set Point → VonNeumannAlgebra H) : Prop :=
  ∀ S U, IsOpen S → IsOpen U → (∀ p ∈ S, ∀ r ∈ U, spacelike p r) →
    N U ≤ (N S).commutant

theorem Local.opposite_le {N : Set Point → VonNeumannAlgebra H} (h : Local N)
    (f : ℝ → ℝ) : N (opposite f) ≤ (N (region f)).commutant :=
  h _ _ (isOpen_region f) (isOpen_opposite f)
    (fun _ hp _ hr => spacelike_opposite hp hr)

/-- Plane algebras on the two sides of a cut. It suffices to know the
difficult inclusion from the commutant into the other side. -/
structure PlaneCut (N : Set Point → VonNeumannAlgebra H) (t : ℝ) (g : ℝ → ℝ) where
  above : VonNeumannAlgebra H
  below : VonNeumannAlgebra H
  dual : above.commutant ≤ below
  above_le : ∀ S, IsOpen S → upperSlice t g ⊆ S → above ≤ N S
  below_le : ∀ S, IsOpen S → lowerSlice t g ⊆ S → below ≤ N S

variable {N : Set Point → VonNeumannAlgebra H} {f g : ℝ → ℝ} {L M t e : ℝ}

theorem PlaneCut.inclusion (c : PlaneCut N t g) (h : Approx f g M t e)
    (hf : Continuous f) (hl : Slope f L) :
    (N (shifted (upperShift L M t e) (region f))).commutant ≤
      N (shifted (lowerShift L M t e) (opposite f)) := by
  have hu := c.above_le _ (isOpen_shifted (isOpen_region f) _) (h.upper hf hl)
  have hv := c.below_le _ (isOpen_shifted (isOpen_opposite f) _) (h.lower hf hl)
  intro B hB
  apply hv
  apply c.dual
  exact VonNeumannAlgebra.mem_commutant_iff.mpr
    (fun A hA => VonNeumannAlgebra.mem_commutant_iff.mp hB A (hu hA))

/-- Exact duality of a Lipschitz null profile from arbitrarily shallow
planar cuts with uniformly vanishing height errors. -/
theorem dual_of_plane {T : Translation H} (hc : T.Covariant N) (hloc : Local N)
    (hf : Continuous f) (hl : Slope f L)
    {ι : Type*} {l : Filter ι} [l.NeBot] {τ ε : ι → ℝ} {g : ι → ℝ → ℝ}
    (ht : Tendsto τ l (𝓝 0)) (he : Tendsto ε l (𝓝 0))
    (hcut : ∀ᶠ i in l, Approx f (g i) M (τ i) (ε i) ∧ Nonempty (PlaneCut N (τ i) (g i))) :
    (N (region f)).commutant = N (opposite f) := by
  obtain ⟨hu, hv⟩ := tendsto_shifts L M ht he
  refine le_antisymm (hc.close hu hv ?_) (hloc.opposite_le f)
  filter_upwards [hcut] with i hi
  obtain ⟨h, ⟨c⟩⟩ := hi
  exact c.inclusion h hf hl

end UniqueCFT.Geometry.Wedge
end
