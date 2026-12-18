module

public import StressTensor.Affine.Norm.Spread.Basic
public import StressTensor.Affine.Collision.Channel
public import UniqueCFT.Observation.Overlap.Regular

/-! At a given mesh all the signals, differences and velocities factor
through finite sets of sites. No uniform estimate is needed to establish
the integrability of each collision term. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Spread

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation.Collision (Signals)

variable {ν : CriticalState} {D : Finset Site} {b : Site → ℝ} {s : ℕ}
    {o : Site} {l Q : ℝ}

private theorem field_bound {Ω : Type*} [Finite Ω] (f : Ω → Site → ℝ) :
    ∃ M : ℝ, ∀ ω (x : Space D s), |f ω (site D s x)| ≤ M := by
  obtain ⟨M, hM⟩ := (Set.finite_range (fun z : Ω × ↥D => |f z.1 z.2|)).bddAbove
  exact ⟨M, fun ω x => hM ⟨(ω, ⟨_, site_mem x⟩), rfl⟩⟩

theorem regular (m : Data ν D b s o l Q) {Y : Type*} [MeasurableSpace Y]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] {p : Y → State D → ℝ}
    (mp : ∀ ω, Measurable (fun y => p y ω)) (hp : ∀ y ω, 0 ≤ p y ω)
    (h1 : ∀ y, ∑ ω, p y ω = 1) (v : Site → ℝ) (j : Fin 3) (n : ℕ) :
    ((Collision.signalData ν D s (site D s) j).terms p (Collision.speed s (site D s) v) n).Regular
      ρ m.μ := by
  let G := Collision.signalData ν D s (id : Site → Site) j
  let u := Collision.speed s (id : Site → Site) v
  have hm (f : Site → ℝ) : Measurable (fun x => f (site D s x)) :=
    (measurable_of_countable f).comp (measurable_site D s)
  refine Signals.terms_regular_of_bounded _ n mp hp h1 (fun ω => hm (G.ξ ω))
    (fun ω => hm (G.delta ω)) ?_ (hm u) (field_bound G.ξ) (field_bound G.delta) ?_ ?_
  · exact (measurable_of_countable (Function.uncurry G.pair)).comp
      (((measurable_site D s).comp measurable_fst).prodMk
        ((measurable_site D s).comp measurable_snd))
  · obtain ⟨K, hK⟩ := (Set.finite_range (fun z : ↥D × ↥D => |G.pair z.1 z.2|)).bddAbove
    exact ⟨K, fun x y => hK ⟨(⟨_, site_mem x⟩, ⟨_, site_mem y⟩), rfl⟩⟩
  · obtain ⟨M, hM⟩ := (Set.finite_range (fun i : ↥D => |u i|)).bddAbove
    exact ⟨M, fun x => hM ⟨⟨_, site_mem x⟩, rfl⟩⟩

end StressTensor.Affine.Spread
end
