module

public import UniqueCFT.Model.Report.Gauge.Output
import Mathlib.Tactic.Ring

/-! The finite analytic formula compares two calibrated physical inputs
at the same relative gain. The error due to the fine exterior is
arbitrarily small relative to the input distance. -/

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

def sample (M : EvenMarker P f) (w : Weight) (u : P.menu.I) (a : P.menu.A)
    (hn : 0 < n) (j : ℕ) (W : Allowed P s) (α : ℝ) :=
  trial M w u a hn j (W.radial w a) (α * W.referenceGain n)

def observed (M : EvenMarker P f) (a : P.menu.A) (j : ℕ) (W : Allowed P s)
    (A : Allowed P (s*n)) (k : ℕ) :=
  test W A j k (fun _ => a) (fun _ => a) (central M A)

theorem observed_limit (M : EvenMarker P f) (w : Weight) (a : P.menu.A) (j : ℕ)
    (h : W.Follows A hn (α * W.referenceGain n)) (hi : A.slot = u) :
    Tendsto (observed M a j W A) atTop (𝓝 (sample M w u a hn j W α)) :=
  trial_limit M w u a hn j h hi

theorem sample_change (M : EvenMarker P f) (w : Weight) (a : P.menu.A) (j : ℕ)
    (h : Forecast ν s r C) (h' : Forecast ν (s*n) r C)
    (hr : P.R ≤ r) (hc : 0 ≤ C) (hm : 0 < m) (hm' : m ≤ P.menu.floor / 2)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hl : LetterClose W V δ) (hl' : LetterClose A B (ε*δ))
    (hy : W.Follows A hn (α * W.referenceGain n)) (hi : A.slot = u)
    (hz : V.Follows B hn (α * V.referenceGain n)) (hi' : B.slot = u) :
    |sample M w u a hn j W α - sample M w u a hn j V α| ≤
      (outputCost P C m * ε + expense C m * charge (2*n) (3*flux j)) * δ := by
  have ht : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop.2 fun k => (eventually_ge_atTop k).mono fun _ h => by omega
  have h₁ := ((observed_limit M w a j hy hi).comp ht).sub (observed_limit M w a j hz hi')
  have h₂ := (remainder_limit m n j).const_add
    ((outputCost P C m * ε + expense C m * charge (2*n) (3*flux j)) * δ)
  rw [add_zero] at h₂
  refine le_of_tendsto_of_tendsto h₁.abs h₂ (.of_forall fun k => ?_)
  let x := fun _ : Site => a
  have hb := output_change M h' hr hc hm hm' hn (mul_nonneg hε hδ) hl' W j (2*k) x x
  have hd := fine_exchange h hr hc hm hm' hn hδ hl B j k x x (central_positive M B)
    (fun σ => (central_unit M B σ).2)
  exact (abs_sub_le _ _ _).trans ((add_le_add hb hd).trans_eq (by ring))

theorem fine_choice (hn : 0 < n) (C m : ℝ) (hε : 0 < ε) :
    ∃ j : ℕ, expense C m * charge (2*n) (3*flux j) ≤ ε := by
  have hh := (fine_limit hn).const_mul (expense C m)
  rw [mul_zero] at hh
  exact (hh.eventually_le_const hε).exists

end UniqueCFT.Report.Gauge
end
