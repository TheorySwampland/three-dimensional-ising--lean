module

public import UniqueCFT.Conformal.Modular.Table.Tile.Select
public import UniqueCFT.Entropy.Pulse.Budget
import UniqueCFT.Conformal.Strict.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! First take the long-word limit with the speed, step and shoulder
held fixed. The guard on the original word is unnecessary here. Only
the modified cost is compared with the desired cap rate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Wedge Geometry.Pulse Entropy.Pulse Entropy.PulseWord Entropy.PulseWord.Algebra
open Entropy.Sweep UniqueCFT.Modular.Inclusion Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H} {G : Ground H}
    {R h τ k b B δ g : ℝ} {s : Speed R h τ k} {f : Profile}

def entries (N : Net H) (Ω : H) (R h τ k : ℝ) (p q : Entropy.PulseWord.Path) : ℝ :=
  (full N Ω R h τ k p q).toReal

def flatCost (N : Net H) (Ω : H) (R : ℝ) :=
  armLimit (netContact Ω (planeNet N) R)

/-- Geometric and finite measurement data at one pulse scale. -/
structure Tested (r : RailSchedule N Ω R) (v : Vacuum Ω) (s : Speed R h τ k) : Prop where
  glue : Gluing N R h τ k
  seam : ∃ u : Frames N Ω h τ k, DiskSeam u R
  dual : TubeDuality N s
  costs : ∃ (a : ℝ) (d : Costs N Ω R h τ k a), d.signed = (r.scale v s).signed

theorem tested_of_synchronized {u : Frames N Ω h τ k} {c : DiskSeam u R}
    {V : RailMotion N Ω R} {r : RailSchedule N Ω R} {v : Vacuum Ω}
    (x : Synchronized c V s r v) (hg : Gluing N R h τ k) (hd : TubeDuality N s)
    (he : Extension N Ω R h τ k) (hc : ∃ C, Path.LinearCap (r.scale v s).signed C) :
    Tested r v s :=
  ⟨hg, ⟨u,c⟩, hd, ⟨_, x.costs (spatialRepresents v.unit) hg hd he hc le_rfl, rfl⟩⟩

namespace Tested

variable {r : RailSchedule N Ω R} {v : Vacuum Ω} (e : Tested r v s)
include e

theorem finite (p q : Entropy.PulseWord.Path) : full N Ω R h τ k p q ≠ ⊤ := by
  obtain ⟨_,c⟩ := e.seam
  obtain ⟨_,d,_⟩ := e.costs
  exact (d.table s.step (c.cuts.realizes v)).finite v p q

theorem fixed (hd : ArmLaw (netContact Ω (planeNet N) R) g) :
    ∃ a, Path.Fixed (entries N Ω R h τ k) (r.scale v s).signed (flatCost N Ω R) h a := by
  obtain ⟨_,c⟩ := e.seam
  obtain ⟨a,d,he⟩ := e.costs
  rw [← he]
  exact ⟨a, (d.table s.step (c.cuts.realizes v)).fixed v hd s.step⟩

theorem rate (V : RailMotion N Ω R) (hd : ArmLaw (netContact Ω (planeNet N) R) g)
    {m : ℕ} {t : Finset ℕ} (l : Layout s f m t) :
    Read N Ω s m ∧ (l.fee N Ω).toReal / (4*m*h) ≤
      baseRate (entries N Ω R h τ k) (r.scale v s).signed h (flatCost N Ω R) +
        l.signed r v / (4*m*h) := by
  obtain ⟨_,c⟩ := e.seam
  obtain ⟨_,a⟩ := e.fixed hd
  have hr := read r v V c (e.dual (long_straight m)) (e.finite _ _)
  exact ⟨hr,rate_le a s.step l.positive (l.bound r v V c hr)⟩

end Tested

def repetitions (B h : ℝ) (M : ℕ) := count (spacing B h) M

def places (B h : ℝ) (M : ℕ) := indices (spacing B h) M

/-- A cofinal subsequence of exactly packed lengths is enough, without
continuity or an ordinary limit for the modified signed cap. -/
def Modified (r : RailSchedule N Ω R) (v : Vacuum Ω) (s : Speed R h τ k)
    (B : ℝ) (f : Profile) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ M : ℕ in atTop,
    ∀ l : Layout s f (repetitions B h M) (places B h M),
      l.signed r v / (4 * (repetitions B h M : ℝ) * h) ≤ b + ε

theorem fixed_choice (K : Kinematics G) (D : CutData K.system)
    (V : RailMotion G.net G.vacuum R)
    {r : RailSchedule G.net G.vacuum R} {v : Vacuum G.vacuum}
    (hd : ArmLaw (netContact G.vacuum (planeNet G.net) R) g)
    (d : Change R B f) (e : Tested r v s) (hk : 0 < k) (ht : h ≤ 1)
    (hu : Modified r v s B f b) (hδ : 0 < δ)
    (he : baseRate (entries G.net G.vacuum R h τ k) (r.scale v s).signed h
      (flatCost G.net G.vacuum R) + b < δ / unitLength B) (L : ℝ) :
    ∃ p : Trial K.system s f, L ≤ p.m*h ∧ p.charge ≤ ENNReal.ofReal δ := by
  obtain ⟨ε,hε,hs⟩ := exists_between he
  have hm := count_tendsto s.step (spacing_pos B h)
  obtain ⟨M,hcap,l,hl,hM⟩ := ((hu _ (sub_pos.mpr hε)).and_eventually
    ((packing_layout s hk d).and ((hm.eventually (eventually_ge_atTop L)).and
      (eventually_gt_atTop 0)))).exists
  have hpos : 0 < ((4:ℝ) * (repetitions B h M : ℝ) * h) :=
    mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr l.positive)) s.step
  have hr := e.rate V hd l
  have hB := d.radius
  have hcost := per_copy (w := (l.fee G.net G.vacuum).toReal) hpos
    (show 0 < unitLength B by unfold unitLength; positivity) hδ.le
    (indices_length s.step ht d.radius M) (hr.2.trans (by
      have hx := hcap l
      refine le_trans (add_le_add le_rfl hx) ?_
      linarith only [hs]))
  have hn := Finset.card_pos.mp ((indices_card (spacing_pos B h) M).symm ▸ hM :
    0 < (indices (spacing B h) M).card)
  obtain ⟨p,hp,hc⟩ := l.select K D r v hr.1 e.glue hn hδ.le hcost
  exact ⟨p,hp.symm ▸ hl,hc⟩

end UniqueCFT.Modular.Table.Tile
end
