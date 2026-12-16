module

public import UniqueCFT.Lattice.Report.Arc.Far.OuterMark
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Slots
import Mathlib.Tactic.Positivity

/-! One exterior estimate works simultaneously for all bounded
normalized test vectors. Every fixed tuple is eventually admitted
as the length scale tends to infinity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile
open Arc.Far (Sample Framed)
open Arc.Separation (Scale)
open Rigidity.Profile.Short (back)

variable {τ : Type*} {V : τ → Type} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace ℝ (V i)] {b : ℕ}

structure ProbeFrame (b : ℕ) (V : τ → Type) [∀ i, NormedAddCommGroup (V i)] where
  sample : Sample τ 1 2
  n : ℕ
  mesh : sample.H = (b:ℝ)^n
  v : ∀ i, V i
  bounded : ∀ i, ‖v i‖ ≤ sample.H

namespace ProbeFrame

variable {B Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] [Fintype τ]
    [∀ i, FiniteDimensional ℝ (V i)]
    (A : ∀ i, V i ≃L[ℝ] V i) (J : ∀ i, V i →ₗ[ℝ] Local B Y)

def marks (p : ProbeFrame b V) : Local B Y :=
  Far.bundle (fun i => shiftA B Y (p.sample.v i) (J i (back (A i) p.n (p.v i))))

theorem framed (a : Y) (hb : 2 ≤ b) :
    Framed ((Sample.scale τ 1 2).pull (sample (b := b) (V := V)))
      (fun p => p.sample.u) (fun p => p.sample.width) (marks A J) := by
  refine Sample.marks (V := V) a sample J (fun i p => back (A i) p.n (p.v i)) ?_
  intro i l
  let L := l.toContinuousLinearMap
  let T := (A i).symm.toContinuousLinearMap
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ‖T‖ (base_one hb)
  refine Scale.coarse_iff.mpr ⟨m+1,‖L‖,norm_nonneg _,fun p => ?_⟩
  change |l _| ≤ ‖L‖ * p.sample.H^(m+1)
  rw [←Real.norm_eq_abs,pow_succ]
  have ht : ‖T‖^p.n ≤ p.sample.H^m := by
    rw [p.mesh,pow_right_comm]
    exact pow_le_pow_left₀ (norm_nonneg _) hm.le _
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_power T p.n (p.v i)).trans
    (mul_le_mul ht (p.bounded i) (norm_nonneg _) ((pow_nonneg (norm_nonneg _) _).trans ht))

end ProbeFrame
end UniqueCFT.Report.Profile
end
