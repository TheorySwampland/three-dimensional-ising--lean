module

public import UniqueCFT.Analysis.Rigidity.SupportLift
public import UniqueCFT.Analysis.Rigidity.ParametricOrder
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Parameters on a least-dimensional analytic supporting plane detect
analytic identities near all nearby observed points. This permits
successive choices of nonvanishing leading coefficients. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.AnalyticSupport

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Set E} (p : AnalyticSupport A)

def parameters : Set p.plane := {v | p.lift v ∈ A}

theorem parameter_zero : (0:p.plane) ∈ p.parameters := by
  change p.lift 0 ∈ A
  rw [p.lift_zero]
  exact p.mem

theorem parameter_map : ∃ Q : E →L[ℝ] p.plane, ∀ v : p.plane, Q v = v := by
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl p.plane
  exact ⟨(p.plane.projectionOnto W hW).toContinuousLinearMap,
    fun v => Submodule.projectionOnto_apply_left hW v⟩

variable {p}

theorem Least.detects_at (hp : p.Least) {v : p.plane} (hv : v ∈ p.parameters)
    (h₀ : p.read (p.lift v) = v) (ha : AnalyticAt ℝ p.read (p.lift v))
    (hi : (fderiv ℝ p.read (p.lift v)).IsInvertible)
    (hu : ∀ᶠ z in 𝓝 (p.lift v), z ∈ A → p.read z ∈ p.plane)
    (hb : ∀ᶠ z in 𝓝 (p.lift v), p.lift (p.read z) = z) :
    Detects p.parameters v := by
  obtain ⟨Q,hQ⟩ := p.parameter_map
  let q : AnalyticSupport A :=
    ⟨p.lift v,hv,fun z => p.read z-(v:E),by rw [h₀,sub_self],ha.sub analyticAt_const,
      by rw [fderiv_sub_const]; exact hi,p.plane,hu.mono fun z hz hm =>
        p.plane.sub_mem (hz hm) v.property⟩
  have hq : q.Least := hp
  intro g hg he
  let G (y : E) := g (v+Q y)
  have hG : AnalyticAt ℝ G 0 := hg.comp_of_eq
    (analyticAt_const.add (Q.analyticAt _)) (by rw [map_zero,add_zero])
  have ht : Tendsto (fun z => Q (p.read z)) (𝓝 (p.lift v)) (𝓝 v) := by
    have h := (Q.continuous.tendsto _).comp ha.continuousAt.tendsto
    simpa only [h₀,hQ,Function.comp_def] using h
  have hz : ∀ᶠ z in 𝓝 q.point, z ∈ A → G (q.read z) = 0 := by
    filter_upwards [hu,hb,ht.eventually he] with z hz hL hg hm
    have hl : (Q (p.read z) : E) = p.read z := by
      have he := congrArg Subtype.val (hQ ⟨p.read z,hz hm⟩)
      exact he
    have hm' : Q (p.read z) ∈ p.parameters := by
      change p.lift (Q (p.read z)) ∈ A
      rwa [hl,hL]
    change g (v+Q (p.read z-v)) = 0
    rw [map_sub,hQ,add_sub_cancel]
    exact hg hm'
  have hd : Tendsto (fun y : p.plane => ((y-v : p.plane) : E)) (𝓝 v) (𝓝 0) := by
    have h : Continuous (fun y : p.plane => ((y-v : p.plane) : E)) :=
      p.plane.subtypeL.continuous.comp (continuous_id.sub continuous_const)
    simpa only [sub_self,Submodule.coe_zero] using h.tendsto v
  filter_upwards [hd.eventually (hq.propagate hG hz)] with y hy
  have hh := hy (y-v).property
  change g (v+Q ((y-v : p.plane) : E)) = 0 at hh
  rwa [hQ,add_sub_cancel] at hh

theorem Least.detects_near (hp : p.Least) :
    ∀ᶠ v in 𝓝 (0:p.plane), v ∈ p.parameters → Detects p.parameters v := by
  have ht : Tendsto p.plane.subtypeL (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using p.plane.subtypeL.continuous.tendsto 0
  have hl : Tendsto (fun v : p.plane => p.lift v) (𝓝 0) (𝓝 p.point) := by
    simpa only [p.lift_zero] using! p.analytic_lift.continuousAt.tendsto.comp ht
  filter_upwards [ht.eventually p.read_lift,hl.eventually p.analytic.eventually_analyticAt,
    hl.eventually p.nearby_regular,hl.eventually (eventually_eventually_nhds.mpr p.contains),
    hl.eventually (eventually_eventually_nhds.mpr p.lift_read)] with v hv ha hi hu hb hm
  exact hp.detects_at hm hv ha hi hu hb

theorem Least.detects (hp : p.Least) : Detects p.parameters 0 :=
  hp.detects_near.self_of_nhds p.parameter_zero

end UniqueCFT.Rigidity.AnalyticSupport
end
