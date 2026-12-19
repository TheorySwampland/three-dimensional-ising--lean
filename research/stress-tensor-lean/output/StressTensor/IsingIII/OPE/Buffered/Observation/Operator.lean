module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Chain.Matrix
public import StressTensor.IsingIII.OPE.Buffered.Identification
public import StressTensor.IsingIII.OPE.Buffered.Observation.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same two exterior cuts enclose either a single stress insertion
or a magnetic pair. Translating the central time plane to zero preserves
the spatial coordinates and the gaps of each factor. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Observation

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (IsMagneticCFTLimit)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (stressLabel)
open UniqueCFT
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place foot join_succ)
open RealTime.Chain (Between)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {mesh : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {w : NormalizationTest} {ha : IsVanishingMesh mesh}
    (D : RealTime.Source h w ha) (M : RealTime.Unit.Model μ R w)

private theorem physical_eq (l : RealTime.Label) (q : Point 2) (y : Place)
    {a b s t : ℝ} (hl : a < q 0) (hr : q 0 < b) (hs : 0 < s) (ht : 0 < t)
    (hy : foot q = y) (h₁ : q 0 - a = s) (h₂ : b - q 0 = t) :
    Tube.physicalLetter D M l q hl hr = RealTime.Kernel.labelOp D M l y hs ht := by
  subst y s t
  rfl

theorem single_cuts (p : Point 2) {d : ℝ} (hd : 0 < d) :
    Between ![p] (Equiv.refl _) ![p 0 - d, p 0 + d] := by
  intro i
  fin_cases i
  change p 0 - d < p 0 ∧ p 0 < p 0 + d
  constructor <;> linarith only [hd]

/-- The central stress insertion has equal heat gaps on both sides. -/
theorem single_operator (p : Point 2) {d : ℝ} (hd : 0 < d) (i j : Fin 3) :
    Tube.chainProduct (Tube.physicalLetter D M) (fun _ : Fin 1 => stressLabel i j)
        ![p] ![p 0 - d, p 0 + d] (single_cuts p hd) =
      D.gap M (foot p) i j hd hd := by
  rw [Tube.chainProduct_single]
  have hb := single_cuts p hd
  exact physical_eq D M (stressLabel i j) p (foot p) (a := p 0 - d) (b := p 0 + d)
    (hb 0).1 (hb 0).2 hd hd rfl (sub_sub_cancel _ _) (add_sub_cancel_left _ _)

theorem pair_cuts (p e : Point 2) (he : radius e = 1) (he0 : 0 < e 0)
    {r d : ℝ} (hr : 0 < r) (hd : r ≤ d) :
    Between ![p - (r/2) • e, p + (r/2) • e] (Equiv.refl _)
      ![p 0 - d, p 0, p 0 + d] := by
  have hp := mul_pos (half_pos hr) he0
  have hu := right_gap (foot p) he hr hd
  rw [plus_time] at hu
  intro i
  fin_cases i
  · change p 0 - d < p 0 - r/2 * e 0 ∧ p 0 - r/2 * e 0 < p 0
    constructor <;> linarith only [hp, hu]
  · change p 0 < p 0 + r/2 * e 0 ∧ p 0 + r/2 * e 0 < p 0 + d
    constructor <;> linarith only [hp, hu]

/-- At full spacing `r` the magnetic chain, with its two scaling factors,
is the damped pair at the spatial projection of the center. -/
theorem pair_operator (p e : Point 2) (he : radius e = 1) (he0 : 0 < e 0)
    {r d : ℝ} (hr : 0 < r) (hd : r ≤ d) :
    (r ^ (2 * Δ) : ℝ) • Tube.chainProduct (Tube.physicalLetter D M) (fun _ : Fin 2 => none)
        ![p - (r/2) • e, p + (r/2) • e] ![p 0 - d, p 0, p 0 + d] (pair_cuts p e he he0 hr hd) =
      dampedPair D M (foot p) e d d r := by
  have hb := pair_cuts p e he he0 hr hd
  have h₁ := minus_before (foot p) (e := e) hr he0
  have h₂ := plus_after (foot p) (e := e) hr he0
  rw [Tube.chainProduct_pair, dampedPair_ordered D M (foot p) e he hr hd hd h₁ h₂, orderedPair]
  refine congrArg (fun A : GNS.space R →L[ℂ] GNS.space R => (r ^ (2 * Δ) : ℝ) • A)
    (congrArg₂ (· * ·) ?_ ?_)
  · refine physical_eq D M none (p - (r/2) • e) (foot (minusSite (foot p) e r))
      (a := p 0 - d) (b := p 0) (hb 0).1 (hb 0).2
      (sub_pos.mpr (left_gap (foot p) he hr hd)) (sub_pos.mpr h₁) ?_ ?_ ?_
    · funext i
      simp only [foot, minusSite, Pi.sub_apply, join_succ]
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, minus_time]
      ring
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, minus_time]
      ring
  · refine physical_eq D M none (p + (r/2) • e) (foot (plusSite (foot p) e r))
      (a := p 0) (b := p 0 + d) (hb 1).1 (hb 1).2
      (sub_pos.mpr h₂) (sub_pos.mpr (right_gap (foot p) he hr hd)) ?_ ?_ ?_
    · funext i
      simp only [foot, plusSite, Pi.add_apply, join_succ]
    · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, plus_time]
      ring
    · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, plus_time]
      ring

#check @stressLabel
#check @Tube.chainProduct_single
#check @Tube.chainProduct_pair
#check @dampedPair_ordered
#check @single_cuts
#print axioms single_cuts
#check @single_operator
#print axioms single_operator
#check @pair_cuts
#print axioms pair_cuts
#check @pair_operator
#print axioms pair_operator

end StressTensor.IsingIII.OPE.Buffered.Observation
end
