module

public import UniqueCFT.Model.Report.Dynamics
public import UniqueCFT.Selection.ChartFiberShift

/-! Above a stable magnetic tangent the compact blocking map is
surjective on the entire fiber of reachable limit states. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Chart

open Filter Set QFTModel.Ising3D Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {n : ℕ}
    {w : Weight} {a : P.menu.A} {i : P.menu.I} {g : Gain P}
    {x : LawProfile} {G V : Set LawProfile} {r : ℝ} (C : Chart P n w a i g V)

def fiber (x : LawProfile) : Set (Space P.menu.A) :=
  C.grid.fiber (magneticOrbit ν p) C.point x

theorem shift (j k : ℕ) : C.grid.shift j k = j+k := rfl

theorem fiber_nonempty (hs : StableOn (magneticOrbit ν p) G)
    (hx : x ∈ G) (hc : x ∈ clusterSet (magneticOrbit ν p)) :
    (C.fiber x).Nonempty :=
  ChartGrid.fiber_nonempty C.shift (P.states_compact w a) C.point_mem hs hx hc

theorem fiber_compact : IsCompact (C.fiber x) :=
  ChartGrid.fiber_compact (P.states_compact w a) C.point_mem

theorem fiber_states : C.fiber x ⊆ P.states w a :=
  ChartGrid.fiber_subset (P.states_compact w a) C.point_mem

set_option synthInstance.maxHeartbeats 100000 in
theorem fiber_invariant (hs : StableOn (magneticOrbit ν p) G)
    (hx : x ∈ G) (hv : V ∈ 𝓝 x) :
    C.fiber x ⊆ C.block.domain ∧ C.block.step '' C.fiber x = C.fiber x := by
  obtain ⟨t,ht⟩ := C.iterate
  exact ChartGrid.fiber_image C.shift (P.states_compact w a) C.point_mem hs hx hv
    C.block.compact.isClosed C.block.uniform.continuousOn ⟨t,fun j => ht j 0⟩

/-- Only a fixed number of steps at the end of a trajectory has to be
reproduced to any prescribed accuracy. The approximation may depend on
the desired precision. -/
def Restarts (x : LawProfile) : Prop :=
  ∀ ε > (0:ℝ), ∃ k : ℕ, ∃ q : Space P.menu.A, ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
    Tendsto (magneticOrbit ν p ∘ C.grid.time ∘ j) atTop (𝓝 x) →
      ∀ᶠ l in atTop, dist (C.point (j l+k)) q ≤ ε

theorem fixed_state (hs : StableOn (magneticOrbit ν p) G) (hx : x ∈ G) (hv : V ∈ 𝓝 x)
    (hc : x ∈ clusterSet (magneticOrbit ν p)) (hr : C.Restarts x) :
    ∃ q ∈ C.block.domain, C.fiber x = {q} ∧ C.block.step q = q := by
  obtain ⟨q,hq⟩ := C.fiber_nonempty hs hx hc
  obtain ⟨hd,he⟩ := C.fiber_invariant hs hx hv
  have hsing : (C.fiber x).Subsingleton := ChartGrid.fiber_subsingleton C.shift hs hx hr
  have hm : C.block.step q ∈ C.fiber x := he ▸ mem_image_of_mem C.block.step hq
  exact ⟨q,hd hq,hsing.eq_singleton_of_mem hq,hsing hm hq⟩

theorem fiber_late {U : Set (Space P.menu.A)} (ho : IsOpen U) (hu : C.fiber x ⊆ U) :
    ∃ W ∈ 𝓝 x, ∀ᶠ j in atTop, magneticOrbit ν p (C.grid.time j) ∈ W → C.point j ∈ U :=
  ChartGrid.fiber_late (P.states_compact w a) C.point_mem ho hu

end UniqueCFT.Report.Radial.Chart
end
