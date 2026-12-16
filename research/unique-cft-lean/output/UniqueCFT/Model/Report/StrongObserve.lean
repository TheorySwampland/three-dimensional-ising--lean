module

public import UniqueCFT.Model.Report.StrongSpectrum
public import UniqueCFT.Model.Report.AnalyticEnergy

/-! No center direction disappears in the observable quotient.
The lower bound is for the actual strong norm and requires no choice
of inverse to the observation on an infinite-dimensional space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Physical

open MeasureTheory Filter QFTModel.Ising3D Lift Rigidity
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 100000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (R : Physical D C x)
    (H : AnalyticChart D (C.asBlock R.active) R.code)

def observation : H.E →L[ℝ] Projection.Target R.fixed w a :=
  (Projection.observe R.fixed w a).comp H.J

theorem decay (ht : D.Transfer R.code) (hc : R.sound.Contracts R.fixed)
    (v : Space P.menu.A) (hv : Projection.observe R.fixed w a v = 0) :
    Tendsto (fun l : ℕ => (D.evenDerivative R.code ^ l) v) atTop (𝓝 0) := by
  obtain ⟨_,_,_,_,hm,_,hy⟩ := R.sound.successor R.eligible R.stationary
  obtain ⟨_,_,_,hM,hp,hr,hb,hd⟩ := hc
  exact hm.observe_decay hy (hm.tendsto_radial w a) R.fixed R.stationary R.sound.scale
    R.sound.interior ht hM hp hr hb hd v hv

theorem observation_zero (ht : D.Transfer R.code) (hc : R.sound.Contracts R.fixed)
    (v : H.E) (hv : R.observation H v = 0)
    (hf : fderiv ℝ H.R H.x v = v) : v = 0 := by
  have he : D.evenDerivative R.code (H.J v) = H.J v := by
    rw [← H.commute,hf]
  have hp (l : ℕ) : (D.evenDerivative R.code ^ l) (H.J v) = H.J v := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ']
      change D.evenDerivative R.code ((D.evenDerivative R.code ^ l) (H.J v)) = _
      rw [ih,he]
  have hl := R.decay ht hc (H.J v) hv
  simp only [hp] at hl
  exact H.injective ((tendsto_nhds_unique tendsto_const_nhds hl).trans (map_zero _).symm)

def observed (M : Germ H.R H.x) : M.Base →L[ℝ] Projection.Target R.fixed w a :=
  (R.observation H).comp M.Base.subtypeL

theorem injective_observed (ht : D.Transfer R.code) (hc : R.sound.Contracts R.fixed)
    (M : Germ H.R H.x) : Function.Injective (R.observed H M) := by
  intro v u he
  have h₀ : R.observation H ((v:H.E) - u) = 0 :=
    (map_sub _ _ _).trans (sub_eq_zero.mpr he)
  have h₁ (y : M.Base) : fderiv ℝ H.R H.x (y:H.E) = y := by
    rw [M.derivative.hasFDerivAt.fderiv]
    exact (congrArg M.A (M.center_base y).symm).trans ((M.split.fixed y).trans (M.center_base y))
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact R.observation_zero H ht hc _ h₀ (by rw [map_sub,h₁,h₁])

theorem observed_bound (ht : D.Transfer R.code) (hc : R.sound.Contracts R.fixed)
    (M : Germ H.R H.x) :
    ∃ c > (0:ℝ), ∀ v : M.Base, ‖v‖ ≤ c*‖Projection.observe R.fixed w a (H.J v)‖ := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  let A := R.observed H M
  obtain ⟨c,hc,ha⟩ := A.toLinearMap.injective_iff_antilipschitz.mp
    (R.injective_observed H ht hc M)
  refine ⟨c,hc,fun v => ?_⟩
  have he : dist v 0 ≤ c * dist (A v) (A 0) := ha.le_mul_dist v 0
  rw [map_zero,dist_zero_right,dist_zero_right] at he
  exact he

end UniqueCFT.Report.Radial.Physical
end
