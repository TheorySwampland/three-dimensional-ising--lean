module

public import UniqueCFT.Model.Report.Projection.Split
public import UniqueCFT.Model.Report.StrongObserve

/-! All the spectral input at the state selected by the microscopic
orbit. The conclusion holds simultaneously on the whole stable patch
and for every sufficiently large odd blocking ratio. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter MeasureTheory QFTModel.Ising3D Selection Rigidity
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V G : Set LawProfile} {x : LawProfile} {r : ℝ}
    {C : Chart P n w a D.slot g V} (R : Physical D C x)

namespace Physical

structure Spectral (R : Physical D C x) : Prop where
  odd : Odd n
  width : 32 ≤ n
  weight : w.value^8*(3/4)<1
  transfer : D.Transfer R.code
  contract : R.sound.Contracts R.fixed
  split : Nonempty (Scaling.Split (D.evenDerivative R.code))
  stronger : ∀ H : AnalyticChart D (C.asBlock R.active) R.code,
    Nonempty (Scaling.Split (fderiv ℝ H.R H.x))

theorem eventually_spectral (P : Protocol ν p) (w : Weight) (hw : w.value^8*(3/4)<1) :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ {a : P.menu.A} {D : Step P n w a}
      {g : Gain P} {V : Set LawProfile} {C : Chart P n w a D.slot g V}
      {x : LawProfile} (R : Physical D C x), R.Spectral := by
  filter_upwards [eventually_ge_atTop 32,Lift.Sound.eventually_split P w hw,
    Step.eventually_transfer w hw,Step.evenDerivative_layers w hw,Projection.eventual_buffer P]
    with n hn hs ht hl hb
  intro ho a D g V C x R
  have hT := ht D (R.sound.encoded_input R.eligible)
  have hc := R.sound.contracts R.eligible R.fixed hw
  refine ⟨ho,hn,hw,hT,hc,hs ho D R.sound R.eligible R.fixed R.stationary,?_⟩
  intro H
  exact R.sound.strong_spectral R.eligible R.fixed R.stationary ho (by omega)
    (hb _) hT (hl D (C.asBlock R.active) R.mem) hc H.derivative H.commute H.kernel

theorem Spectral.germ {R : Physical D C x} (h : R.Spectral) :
    ∃ (T : Space P.menu.A → Space P.menu.A) (M : Germ T R.code),
      M.A = D.evenDerivative R.code ∧
      ∀ᶠ y in 𝓝 R.code, y ∈ C.block.domain → T y = C.block.step y := by
  obtain ⟨hc,hd⟩ := R.differential h.width h.weight
  obtain ⟨T,ht,hu⟩ := extend_strict R.mem hd
  obtain ⟨S⟩ := h.split
  exact ⟨T,⟨_,S,(hu.self_of_nhds R.mem).trans R.fixed_code,hc,ht⟩,rfl,hu⟩

theorem Spectral.analytic_germ {R : Physical D C x} (h : R.Spectral)
    (H : AnalyticChart D (C.asBlock R.active) R.code) :
    ∃ M : Germ H.R H.x, M.A = fderiv ℝ H.R H.x ∧ Function.Injective (R.observed H M) ∧
      ∃ c > (0:ℝ), ∀ v : M.Base, ‖v‖ ≤ c*‖Projection.observe R.fixed w a (H.J v)‖ := by
  obtain ⟨S⟩ := h.stronger H
  let M := H.germ R.mem R.fixed_code S
  exact ⟨M,rfl,R.injective_observed H h.transfer h.contract M,
    R.observed_bound H h.transfer h.contract M⟩

end Physical

theorem spectral_neighborhood (hs : StableOn (magneticOrbit ν p) G)
    (hc : G ⊆ clusterSet (magneticOrbit ν p)) (hx : x ∈ G) (hr : r < 1/2)
    (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ P : Protocol ν p, Nonempty (Restart.Marker P) ∧ ∃ (i : P.menu.I) (V : Set LawProfile),
      IsOpen V ∧ x ∈ V ∧
      ∀ w : Weight, w.value^8*(3/4)<1 → ∀ᶠ n : ℕ in atTop, Odd n → ∀ (a : P.menu.A),
        ∃ (D : Step P n w a) (C : Chart P n w a D.slot (D.policy V) V),
          D.slot = i ∧ ∀ y ∈ G ∩ V, ∃ R : Physical D C y, R.Spectral := by
  obtain ⟨P,hM,i,V,ho,hx',h⟩ := physical_neighborhood hs hc hx hr hp
  refine ⟨P,hM,i,V,ho,hx',fun w hw => ?_⟩
  filter_upwards [h,Physical.eventually_spectral P w hw] with n hn ht ho' a
  obtain ⟨D,C,hi,hc⟩ := hn w a
  refine ⟨D,C,hi,fun y hy => ?_⟩
  obtain ⟨R⟩ := hc y hy
  exact ⟨R,ht ho' R⟩

end UniqueCFT.Report.Radial
end
