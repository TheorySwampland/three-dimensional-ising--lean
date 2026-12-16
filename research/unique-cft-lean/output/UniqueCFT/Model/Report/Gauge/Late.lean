module

public import UniqueCFT.Model.Report.Gauge.Physical
public import UniqueCFT.Lattice.Report.Restart.AdmitSquare
public import UniqueCFT.Lattice.Report.Restart.Tame
public import UniqueCFT.Lattice.Report.Speed.Tight
import Mathlib.Tactic.Linarith

/-! Every sufficiently large block ratio admits this construction.
The eventual threshold and the analytic rule may depend on the
requested contraction strength. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing Filter Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D n k j s : ℕ} {z i : Site} {I J T S U : Finset Site}
    {F G X Y : Reading} {r C ρ ε δ m t : ℝ}

open Probe Restart Radial
open Instrument (likelihood)

variable {f : RealTest} {M : EvenMarker P f} {W V : Allowed P s} {A B : Allowed P (s*n)}
    {hn : 0 < n} {w : Weight} {a : P.menu.A} {u : P.menu.I} {α β : ℝ}

variable {L R q c ξ r₀ : ℝ}

private theorem purchase (C : ℝ) (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ C * η ≤ δ := by
  have hp : 0 < |C| + 1 := by positivity
  refine ⟨δ/(|C|+1),div_pos hδ hp,?_⟩
  exact (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (div_pos hδ hp).le).trans_eq
      (mul_div_cancel₀ _ hp.ne')

theorem late (M : EvenMarker P f) (u : P.menu.I) (good : ℕ → ℕ → Prop)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hL : 0 ≤ L)
    (hR : P.R ≤ R) (hc : 0 < c) (hC : 0 ≤ C) (hm : 0 < m) (hm' : m ≤ P.menu.floor / 2)
    (hf : ∀ D, 0 < D → Forecast ν D R C)
    (he : 0 ≤ ε) (he' : ε + ε ≤ c*r) (hd : drift C m L ε ≤ c)
    (hs : ∀ᶠ D : ℕ in atTop, Small ν D ρ ε)
    (hρ : 0 < ρ) (hfc : HasCompactSupport ⇑f) (hft : tsupport ⇑f ⊆ Metric.ball 0 ρ)
    (hsig : ∀ᶠ n : ℕ in atTop, signal P n (good n) f q c ε)
    (had : ∀ᶠ n : ℕ in atTop, ∃ H : P.Ready n r, Admissible P n r L ∧ admission H L)
    (htame : Tame P) (hr₀ : r₀ < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r₀)
    (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ H : P.Ready n r, Admissible P n r L ∧ admission H L ∧
      ∀ (w : Weight) (a : P.menu.A), ∃ D : Step P n w a, calibrated D u (good n) r δ := by
  obtain ⟨ξ,hξ,hδ'⟩ := purchase (1+4/c) hδ
  obtain ⟨η,hη,hb⟩ := purchase (outputCost P C m) (half_pos hξ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  obtain ⟨d,_,hd'⟩ := P.eventually_tight hr₀ hp hr
  filter_upwards [eventually_ge_atTop N,hd',hsig,had,htame.reference_letter hη,
    central_inner M hρ hfc hft] with n hn hJ hsig' hH hcon ht
  obtain ⟨H,hs',ha⟩ := hH
  obtain ⟨J,hinit⟩ := hJ
  refine ⟨H,hs',ha,?_⟩
  exact physical M u (good n) H ha hr' hL hR hc hC hm hm' hf he he' hd
    (fun s h => hN (s*n) (hn.trans (Nat.le_mul_of_pos_left n h))) ht hsig'
    hη.le hξ hb hcon hδ' J hinit

end UniqueCFT.Report.Gauge
end
