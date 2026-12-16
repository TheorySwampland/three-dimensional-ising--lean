module

public import UniqueCFT.Lattice.Report.Gauge.Coarse
public import UniqueCFT.Lattice.Report.Stationary
import Mathlib.Tactic.Ring

/-! The physical conditional tables are uniformly Lipschitz in the
letter distance at each sufficiently large scale. The estimate does
not depend on the length or probability of the prescribed record. -/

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

open Instrument (likelihood)

variable {W V : Allowed P D}

theorem Forecast.atom_gap (h : Forecast ν D r C) (hr : P.R ≤ r) (hc : 0 ≤ C)
    (hx : Positive T X) (hd : Disjoint T (cell D z)) (hl : Restart.LetterClose W V δ)
    (b : P.menu.A) :
    |weightedMean ν X (atom W z b) - weightedMean ν X (atom V z b)| ≤ C * δ := by
  have h₁ := atom_inner W hr z b
  have h₂ := atom_inner V hr z b
  obtain ⟨Q,hq,hQ,hpair⟩ := h z (fun σ => atom W z b σ - atom V z b σ)
    (fun σ τ e => congrArg₂ (· - ·) (h₁ σ τ e) (h₂ σ τ e))
  have he : weightedMean ν X (fun σ => atom W z b σ - atom V z b σ) =
      weightedMean ν X Q := by
    unfold weightedMean
    apply congrArg (· / _)
    simp only [mul_comm (X _) _]
    exact hpair T X hx.support hd
  rw [← mean_sub ν hx.support h₁ h₂,he]
  exact hx.abs_mean ν hq fun σ => (hQ σ).trans (mul_le_mul_of_nonneg_left (hl z b) hc)

def full := ∑' z, loss 1 z

theorem full_nonneg : 0 ≤ full := tsum_nonneg fun z => loss_nonneg 1 z

theorem loss_le (z : Site) : loss 1 z ≤ full :=
  (loss_summable (by decide : 0 < 1)).le_tsum z (fun i _ => loss_nonneg _ i)

theorem coarse_all (h : Forecast ν D r C) (hr : P.R ≤ r) (hc : 0 ≤ C)
    (hm : 0 < m) (hm' : m ≤ P.menu.floor / 2)
    (hx : Positive T X) (hd : Disjoint T (region D (box j)))
    (hf : SpinLocal (cell D 0) F) (hu : ∀ σ, |F σ| ≤ 1)
    (hδ : 0 ≤ δ) (hl : Restart.LetterClose W V δ) (x : Site → P.menu.A) :
    |weightedMean ν (fun σ => X σ * likelihood W.copies (collar j) x σ) F -
      weightedMean ν (fun σ => X σ * likelihood V.copies (collar j) x σ) F| ≤
      expense C m * charge 1 full * δ :=
  coarse h hr hc hm hm' full_nonneg hx hd hf hu hδ hl x fun z hz K G hg hb =>
    (contrast_collar K x hx hd hf hu hz G hg hb).trans (loss_le z)

def conditionCost (C m : ℝ) := expense C m * charge 1 full + C

theorem conditionCost_nonneg (hc : 0 ≤ C) (m : ℝ) : 0 ≤ conditionCost C m :=
  add_nonneg (mul_nonneg (expense_nonneg hc _) (charge_nonneg 1 full_nonneg)) hc

theorem condition_estimate (h : Forecast ν D r C) (hr : P.R ≤ r) (hc : 0 ≤ C)
    (hm : 0 < m) (hm' : m ≤ P.menu.floor / 2)
    (hδ : 0 ≤ δ) (hl : Restart.LetterClose W V δ)
    (i : Site) (x : Site → P.menu.A) (b : P.menu.A) :
    |(W.conditional i x).mass b - (V.conditional i x).mass b| ≤ conditionCost C m * δ := by
  let y := fun j => x (j+i)
  let E := ExteriorBox.cube 0
  rw [W.conditional_shift i,V.conditional_shift i]
  apply le_of_tendsto (((W.limit 0 E y b).sub (V.limit 0 E y b)).abs)
  refine .of_forall fun j => ?_
  have he : E.cells j = collar j := by
    change (around 0 j).erase 0 = _
    rw [around_zero]
  have h₁ := coarse_all (j := j) h hr hc hm hm' (Positive.const ∅ zero_lt_one)
    (by simp) (atom_positive W 0 b).support
    (fun σ => by rw [abs_of_pos ((atom_positive W 0 b).pos σ)]; exact atom_upper _ _ _ _) hδ hl y
  simp only [one_mul] at h₁
  have h₂ := h.atom_gap hr hc (record_positive (fun _ => V) y (collar j)) (collar_away D j) hl b
  rw [he,conditionCost,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end UniqueCFT.Report.Gauge
end
