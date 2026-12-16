module

public import UniqueCFT.Lattice.Report.Polymer.Mixture
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! Passage from finite exterior constraints to a full fine boundary,
followed by exact cancellation of the reference radial potential. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open Response.Block (owner owner_mem owner_eq)
open Seam (cell)
open Entropy (Pattern)
open Radial.Step (input)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n j k : ℕ} {w : Radial.Weight} {a : P.menu.A}
    {D : Radial.Step P n w a} {r C δ ε : ℝ} {I J T : Finset Site}

namespace Frame

open Instrument (blockLaw)
open Speed (partition partition_pos)

variable (F : Frame D s) (j : ℕ) (v : Radial.Space P.menu.A)
    (b : Site → P.menu.A) {z : ℂ}

def partitionMean :=
  (Radial.finite w (fun _ => a) (fun _ : ↥(input n j) => a)
    (F.W.radial w a)).mean (F.tilt j v b)

theorem partitionMean_pos : 0 < F.partitionMean j v b :=
  Law.mean_pos _ (F.tilt_pos _ _ _)

set_option synthInstance.maxHeartbeats 120000 in
theorem partitionMean_eq :
    F.partitionMean j v b = partition (fun y => D.logWeight j b y v) /
      Radial.total w (fun _ => a) (fun _ : ↥(input n j) => a) (F.W.radial w a) := by
  rw [partitionMean,Law.mean,partition,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [D.exp_logWeight,tilt,Radial.finite]
  simp only [div_mul_eq_mul_div,← mul_assoc,← Real.exp_add,map_sub,add_sub_cancel]

theorem trial_eq :
    Complex.exp (D.trial j b v : ℂ) =
      (F.partitionMean j v b : ℂ) / (F.partitionMean j v (substitute a b) : ℂ) := by
  have : Nonempty P.menu.A := ⟨a⟩
  rw [← Complex.ofReal_exp,Radial.Step.trial,Function.update_eq_self,
    Real.exp_sub,Radial.Step.logPartition,Radial.Step.logPartition,
    Real.exp_log (partition_pos _),Real.exp_log (partition_pos _),
    partitionMean_eq,partitionMean_eq,← Complex.ofReal_div,
    div_div_div_cancel_right₀ (Radial.total_pos _ _ _ _).ne']
  rfl

def finiteMean (E : Finset Site) :=
  (blockLaw F.W.copies ν.val (input n j) E (fun _ => a)).mean (F.tilt j v b)

theorem finiteMean_limit :
    Tendsto (fun k => (F.finiteMean j v b ((Outside.cube (input n j)).cells k) : ℂ))
      atTop (𝓝 (F.partitionMean j v b : ℂ)) := by
  rw [partitionMean,F.W.finite_radial]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (F.W.limit.block_mean (Outside.cube (input n j)) (fun _ => a) (fun _ => a) (F.tilt j v b))

theorem to_trial (hc : 0 ≤ C)
    (h : ∀ E, Disjoint E (input n j) →
      Tracks z C (F.finiteMean j v b E : ℂ) (F.finiteMean j v (substitute a b) E : ℂ)) :
    ‖z - Complex.exp (D.trial j b v : ℂ)‖ ≤ C := by
  have hh := Tracks.limit (F.finiteMean_limit j v b) (F.finiteMean_limit j v (substitute a b))
    (.of_forall fun k => h _ ((Outside.cube (input n j)).avoids k))
  rw [F.trial_eq j v b]
  exact hh.ratio (Complex.ofReal_ne_zero.mpr (F.partitionMean_pos j v _).ne') hc

end Frame

end UniqueCFT.Report.Polymer
end
