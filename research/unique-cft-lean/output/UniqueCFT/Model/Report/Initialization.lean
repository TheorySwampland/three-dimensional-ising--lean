module

public import UniqueCFT.Model.Report.Fiber
public import UniqueCFT.Lattice.Report.Radial.Reset

/-! The fixed-slot reset is admissible late on every sequence
approaching a stable base observation. Its radial limit is independent
of the choice of sequence and of the incoming history. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Chart

open Filter Set QFTModel.Ising3D Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {n : ℕ}
    {w : Weight} {a : P.menu.A} {i : P.menu.I} {g : Gain P}
    {x : LawProfile} {G V : Set LawProfile} {j : ℕ → ℕ} (C : Chart P n w a i g V)

def beginState (k : ℕ) : Allowed P (scale C.s n k) :=
  if h : P.applicable (scale C.s n k) i then Allowed.initial h else C.orbit.state k

theorem begin_eq {k : ℕ} (h : P.applicable (scale C.s n k) i) :
    C.beginState k = Allowed.initial h := dite_eq_left h

theorem eventual_slot (hs : StableOn (magneticOrbit ν p) G) (hx : x ∈ G) (hv : V ∈ 𝓝 x)
    (hj : Tendsto j atTop atTop) (hy : Tendsto (magneticOrbit ν p ∘ C.grid.time ∘ j) atTop (𝓝 x)) :
    ∀ᶠ l in atTop, (C.orbit.state (j l)).slot = i := by
  let u := fun l => j l - 1
  have hu : Tendsto u atTop atTop := ChartGrid.behind_atTop hj 1
  have hY := ChartGrid.stable_behind C.shift hs hx hj hy 1
  obtain ⟨T,hT⟩ := C.uses
  filter_upwards [((C.grid.time_atTop C.shift).comp hu).eventually_ge_atTop T,
    ChartGrid.stable_confined C.shift hs hx hv hu hY 1,hj.eventually_ge_atTop 1]
    with l ht hc hl
  have he := hT (u l) 0 ht hc
  rwa [Nat.add_zero,show u l + 1 = j l from Nat.sub_add_cancel hl] at he

theorem eventual_ahead (hs : StableOn (magneticOrbit ν p) G) (hx : x ∈ G) (hv : V ∈ 𝓝 x)
    (hj : Tendsto j atTop atTop) (hy : Tendsto (magneticOrbit ν p ∘ C.grid.time ∘ j) atTop (𝓝 x))
    (k : ℕ) :
    ∀ᶠ l in atTop, (C.orbit.state (j l+k)).slot = i :=
  C.eventual_slot hs hx hv (j := fun l => j l+k)
    (tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) hj)
    (ChartGrid.stable_ahead C.shift hs hx hj hy k)

theorem eventual_initial (hs : StableOn (magneticOrbit ν p) G) (hx : x ∈ G) (hv : V ∈ 𝓝 x)
    (hj : Tendsto j atTop atTop) (hy : Tendsto (magneticOrbit ν p ∘ C.grid.time ∘ j) atTop (𝓝 x)) :
    ∀ᶠ l in atTop, ∃ h : P.applicable (scale C.s n (j l)) i,
      (C.beginState (j l)).radial w a = (Allowed.initial h).radial w a := by
  filter_upwards [C.eventual_slot hs hx hv hj hy] with l hl
  have h : P.applicable (scale C.s n (j l)) i := by
    exact Eq.mp (congrArg (P.applicable (scale C.s n (j l))) hl) (C.orbit.state (j l)).applies
  exact ⟨h,by rw [C.begin_eq h]⟩

theorem width_law {μ : FieldLaw} (hj : Tendsto j atTop atTop)
    (hy : Tendsto (magneticOrbit ν p ∘ C.grid.time ∘ j) atTop (𝓝 (lawProfile μ))) :
    Tendsto (fun l => normalizedFieldLaw ν p (scale C.s n (j l) : ℝ)⁻¹) atTop (𝓝 μ) := by
  have he := ((isSubsequentialScalingLimit_iff_magneticOrbit
    ((C.grid.time_atTop C.shift).comp hj)).mpr hy).2
  refine he.congr fun l => ?_
  exact congrArg (normalizedFieldLaw ν p) (C.orbit.mesh_time C.ratio (j l))

theorem initial_limit (hs : StableOn (magneticOrbit ν p) G) (hx : x ∈ G) (hv : V ∈ 𝓝 x)
    (hc : x ∈ clusterSet (magneticOrbit ν p)) :
    ∃ q ∈ P.states w a, ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
      Tendsto (magneticOrbit ν p ∘ C.grid.time ∘ j) atTop (𝓝 x) →
      Tendsto (fun l => (C.beginState (j l)).radial w a) atTop (𝓝 q) := by
  obtain ⟨_,μ,_,rfl⟩ := mem_clusterSet_magneticOrbit_iff.mp hc
  obtain ⟨_,j,hj,hy,_⟩ := C.fiber_nonempty hs hx hc
  obtain ⟨_,q,_,hq,_⟩ := reset_subseq (m := fun l => scale C.s n (j l))
    (q := fun l => (C.beginState (j l)).radial w a) (C.width_law hj hy)
    (C.eventual_initial hs hx hv hj hy)
  exact ⟨q,hq.1,fun u hu hy' => hq.tendsto (m := fun l => scale C.s n (u l))
    (C.width_law hu hy') (C.eventual_initial hs hx hv hu hy')⟩

end UniqueCFT.Report.Radial.Chart
end
