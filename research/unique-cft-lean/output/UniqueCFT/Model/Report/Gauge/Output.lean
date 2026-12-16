module

public import UniqueCFT.Model.Report.ProbeCenter
public import UniqueCFT.Lattice.Report.Gauge.Uniform
public import UniqueCFT.Lattice.Report.Gauge.Compare
public import UniqueCFT.Lattice.Report.Gauge.TrialLimit
import Mathlib.Tactic.Ring

/-! The calibration bit of a mixed microscopic record. The central and
outer substitutions are estimated separately, with constants independent
of both exterior cutoffs. -/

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

theorem central_positive (M : EvenMarker P f) (Y : Allowed P D) :
    Positive (cell D 0) (central M Y) :=
  ⟨((Y.copies 0).mean_local _).mono (Y.copies_sites 0),fun σ => (central_unit M Y σ).1⟩

theorem central_abs (M : EvenMarker P f) (Y : Allowed P D) (σ : SpinConfiguration) :
    |central M Y σ| ≤ 1 := by
  rw [abs_of_pos (central_unit M Y σ).1]
  exact (central_unit M Y σ).2

theorem mean_central (M : EvenMarker P f) (Y : Allowed P D) (hx : Positive T X) :
    weightedMean ν X (central M Y) =
      ∑ b, weightedMean ν X (atom Y 0 b) * (if M.tag b then 1 else 0) := by
  let g := fun b => if M.tag b then (1:ℝ) else 0
  have hi (b : P.menu.A) (_ : b ∈ Finset.univ) :
      Integrable (fun σ => X σ * (atom Y 0 b σ * g b)) ν.val.toMeasure :=
    (hx.support.product (show SpinLocal (cell D 0) (fun σ => atom Y 0 b σ * g b)
      from fun σ τ e => congrArg (· * g b) ((atom_positive _ _ _).support σ τ e))).integrable _
  change weightedMean ν X (fun σ => ∑ b, atom Y 0 b σ * g b) =
    ∑ b, weightedMean ν X (atom Y 0 b) * g b
  rw [weightedMean]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ hi,Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [weightedMean,← mul_assoc,integral_mul_const,mul_div_right_comm]

def letterCost (P : Protocol ν p) (C : ℝ) := (Fintype.card P.menu.A:ℝ) * C

theorem central_change (M : EvenMarker P f) {Y Z : Allowed P D}
    (h : Forecast ν D r C) (hr : P.R ≤ r) (hc : 0 ≤ C)
    (hx : Positive T X) (hd : Disjoint T (cell D 0)) (hl : LetterClose Y Z δ) :
    |weightedMean ν X (central M Y) - weightedMean ν X (central M Z)| ≤
      letterCost P C * δ := by
  rw [mean_central M Y hx,mean_central M Z hx,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he (b : P.menu.A) : |weightedMean ν X (atom Y 0 b) * (if M.tag b then 1 else 0) -
      weightedMean ν X (atom Z 0 b) * (if M.tag b then 1 else 0)| ≤ C*δ := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by split <;> norm_num)).trans
      (h.atom_gap hr hc hx hd hl b)
  refine (Finset.sum_le_sum (fun b _ => he b)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,letterCost,mul_assoc]

theorem record_test (W : Allowed P s) (A : Allowed P (s*n)) (j k : ℕ)
    (x y : Site → P.menu.A) :
    Positive (region s (layer n j k) ∪ region (s*n) (collar j))
      (fun σ => likelihood W.copies (layer n j k) y σ * likelihood A.copies (collar j) x σ) :=
  (record_positive (fun _ => W) y _).product (record_positive (fun _ => A) x _)

theorem outside_test (hs : 0 < s) (hn : 0 < n) (j k : ℕ) :
    Disjoint (region s (layer n j k) ∪ region (s*n) (collar j)) (cell (s*n) 0) :=
  Finset.disjoint_union_left.mpr
    ⟨(layer_away hs hn j k).mono_right (region_cell _ (zero_mem j)),collar_away _ _⟩

def outputCost (P : Protocol ν p) (C m : ℝ) := letterCost P C + expense C m * charge 1 full

theorem outputCost_nonneg (P : Protocol ν p) (hc : 0 ≤ C) (m : ℝ) : 0 ≤ outputCost P C m :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) hc)
    (mul_nonneg (expense_nonneg hc _) (charge_nonneg 1 full_nonneg))

theorem output_change (M : EvenMarker P f) (h : Forecast ν (s*n) r C)
    (hr : P.R ≤ r) (hc : 0 ≤ C) (hm : 0 < m) (hm' : m ≤ P.menu.floor / 2)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hl : LetterClose A B δ)
    (W : Allowed P s) (j k : ℕ) (x y : Site → P.menu.A) :
    |test W A j k x y (central M A) - test W B j k x y (central M B)| ≤
      outputCost P C m * δ := by
  have h₁ := central_change M h hr hc (record_test W A j k x y) (outside_test W.pos hn j k) hl
  have h₂ := coarse_all h hr hc hm hm'
    (record_positive (fun _ => W) y (layer n j k)) (layer_away W.pos hn j k)
    (central_positive M B).support (central_abs M B) hδ hl x
  rw [outputCost,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end UniqueCFT.Report.Gauge
end
