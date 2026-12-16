module

public import UniqueCFT.Selection.Loop.Cutoff
public import UniqueCFT.Entropy.Repair.Moment
public import UniqueCFT.Entropy.Repair.LoopTest

/-! The actual endpoint loop on the law of an angular probe. Both the
common pressure and the original angular measurements are functions of
the same lattice state and radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real UniqueCFT.Geometry Entropy Entropy.Sweep
open scoped Topology

/-- Lattice input for one physical angular profile. -/
structure LoopData (P : AngularProfile) (S : Finset Site → ℝ) (M : ℝ) : Prop where
  entropy : StripEntropy S M
  flip : Entropy.Sweep.Inner.FlipInvariant S
  balance : Shoulder.Balance S P.η
  force : ∃ C, ForceControl (Shoulder.force S) P.η C
  profile : P.U = loopProfile S (Shoulder.force S)

namespace AngularProbe

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} (Q : AngularProbe P Ω)
    {S : Finset Site → ℝ} {M : ℝ} (h : LoopData P S M)

def loop (t : ℕ → ℝ) (ij : ℕ × ℕ) (z : Sample Ω) : LoopMeasurement :=
  Shoulder.measured h.entropy (exp_pos (t ij.2)) (cap_pos (t ij.2) z) (cap_small _ _)
    (Q.cutoff_mem ij z).1.le ((Q.cutoff_mem ij z).2.trans h.balance.angle.le)

def baseline (t : ℕ → ℝ) (ij : ℕ × ℕ) (z : Sample Ω) : LoopReference :=
  Shoulder.pair h.entropy h.flip (exp_pos (t ij.2)) (inner_pos (t ij.2) z) (cap_pos (t ij.2) z)
    (Q.cutoff_mem ij z).1 ((Q.cutoff_mem ij z).2.trans_lt h.balance.angle)

theorem loop_balance (t : ℕ → ℝ) (ij : ℕ × ℕ) (z : Sample Ω) :
    (Q.loop h t ij z).Balanced :=
  Repair.loop_balance h.entropy (exp_pos _) (cap_pos _ z) (cap_small _ _)
    (Q.cutoff_mem ij z).1.le ((Q.cutoff_mem ij z).2.trans h.balance.angle.le) _ _

theorem forces (t : ℕ → ℝ) (ij : ℕ × ℕ) (z : Sample Ω) :
    let q := Q.loop h t ij z
    let p := Q.baseline h t ij z
    q.read.inner = p.pos.full ∧ q.read.inner = p.neg.full ∧ q.read.outer = p.exit.full :=
  Shoulder.pair_force h.entropy h.flip h.balance (exp_pos (t ij.2)) (inner_pos (t ij.2) z)
    (cap_pos (t ij.2) z) (cap_small _ _) (Q.cutoff_mem ij z)

theorem upper_match (t : ℕ → ℝ) (ij : ℕ × ℕ) (z : Sample Ω) :
    (Q.baseline h t ij z).pos.factor = (Q.loop h t ij z).R + (Q.loop h t ij z).r ∧
    (Q.baseline h t ij z).pos.bulk = (Q.loop h t ij z).bulk :=
  ⟨rfl, Shoulder.positive_bulk h.entropy h.flip (exp_pos _) (inner_pos _ z) (cap_pos _ z)
    (cap_small _ _) (Q.cutoff_mem ij z).1 ((Q.cutoff_mem ij z).2.trans_lt h.balance.angle)⟩

theorem loop_finite (t : ℕ → ℝ) (ij : ℕ × ℕ) :
    ∃ m, LoopTest (Q.law t ij) (fun z => (Q.loop h t ij z).read) m := by
  have := Q.probability
  have hμ : IsProbabilityMeasure (Q.law t ij) := Q.physical.probability (t ij.2) Q.μ
  obtain ⟨hR,hr⟩ := Q.radii t ij
  obtain ⟨C,hf⟩ := h.force
  have hb := Q.observed_cutoff t ij
  have hn := Observed.const (Q.law t ij) (exp (t ij.2))
  have hp := fun z => (Q.cutoff_mem ij z).1.le
  exact Repair.loop_test h.entropy hf hn hR hr hb
    (Shoulder.observed_normal h.entropy hn hR hr hb hp)
    (fun _ => exp_pos _) (cap_pos _) (cap_small _) hp
    (fun z => (Q.cutoff_mem ij z).2.trans h.balance.angle.le)
    (Eventually.of_forall (Q.cutoff_mem ij))

theorem loop_reading (hl : Q.localRadii) (t : ℕ → ℝ) (ij : ℕ × ℕ) :
    ∀ᵐ z ∂Q.law t ij, (Q.loop h t ij z).read.potential / 2 =
      P.U (logRadii z.1) (P.scale ij.1 * Q.β z.2) := by
  have hx : ∀ᵐ z ∂Q.law t ij,
      LoopRange ((logRadii z.1).1 - t ij.2, (logRadii z.1).2 - t ij.2) :=
    Measure.quasiMeasurePreserving_fst.ae (hl (t ij.2))
  filter_upwards [hx, Q.cutoff_eq t ij] with z hz he
  rw [h.profile, ← he]
  exact Shoulder.measured_potential h.entropy (exp_pos _) (cap_pos _ z) (cap_small _ _)
    (Q.cutoff_mem ij z).1.le ((Q.cutoff_mem ij z).2.trans h.balance.angle.le)
    (scaled_outer (z := z) hz).symm (scaled_inner _ z).symm

end AngularProbe
end UniqueCFT.Selection
end
