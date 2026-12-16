module

public import UniqueCFT.Lattice.Report.Responsive
public import UniqueCFT.Lattice.Report.AllMesh
import Mathlib.Tactic.Linarith

/-! Physical block instruments on all sufficiently large integer widths.
The admissible neighborhood is stable under perturbations. It keeps
a uniform floor, spin reversal, a signed magnetic coefficient, and the
conditional specification on all exterior letter assignments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D Mixing
open Annulus (core)
open Entropy (Pattern)
open Response (Functional Magnetic)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {s : ℕ}

/-- All dimensional constants and all formulas are chosen before the
block width, exterior history and choice of perturbation. -/
structure Protocol (ν : CriticalState) (p : NormalizationTest) where
  L : Functional
  K : ℝ
  magnetic : Magnetic ν L K
  r : ℝ
  R : ℝ
  V : ℝ
  positive : 0 < r
  width : r < R
  buffer : R < V
  inside : V < 1/2
  menu : Menu ν p L r R V (Reach.rate / 196) K
  ring : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ D : ℕ, a * (D : ℝ) = 1 →
    ScreensRing ν a r D (Reach.rate / 196) Reach.rate

theorem exists_protocol (ν : CriticalState) (p : NormalizationTest) :
    Nonempty (Protocol ν p) := by
  obtain ⟨L, K, hL⟩ := Response.exists_magnetic ν
  obtain ⟨s, hs, hb, h⟩ := ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))
      : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 / 10).and (eventually_screensRing ν Reach.rate_pos))).exists
  let r := 1 / 2 - 2 * s
  let R := 1 / 2 - s
  let V := 1 / 2 - s / 2
  have hr : 0 < r := by unfold r; linarith
  have hR : r < R := by unfold r R; linarith
  have hv : R < V := by unfold R V; linarith
  have hV : V < 1 / 2 := by unfold V; linarith
  obtain ⟨P⟩ := exists_menu hL p hr hR hv (hV.le.trans (by norm_num))
    (show 0 < Reach.rate / 196 by have := Reach.rate_pos; positivity)
  refine ⟨⟨L, K, hL, r, R, V, hr, hR, hv, hV, P, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds hs)] with a hp hw D hh
  exact h a hp D hh hw r hr (by unfold r; linarith)

namespace Protocol

variable (P : Protocol ν p)

abbrev domain (s : ℕ) (i : P.menu.I) := core (P.menu.radius i) (s : ℝ)⁻¹

def target (s : ℕ) (i : P.menu.I) : Pattern (P.domain s i) → Law P.menu.A :=
  (P.menu.rule i).sensor.rule ν p (s : ℝ)⁻¹ (P.domain s i)

def applicable (s : ℕ) (i : P.menu.I) : Prop :=
  0 < s ∧ ScreensRing ν (s : ℝ)⁻¹ P.r s (Reach.rate / 196) Reach.rate ∧
    Responsive ν p P.L (P.menu.radius i) P.V (Reach.rate / 196) P.menu.slack
      P.menu.low P.K (s : ℝ)⁻¹ (P.menu.rule i).sensor P.menu.mark

theorem late : ∀ᶠ s in atTop, ∃ i, P.applicable s i := by
  have ht : Tendsto (fun s : ℕ => (s : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually P.ring, ht.eventually P.menu.late]
    with s hs hr hm
  obtain ⟨i, hi⟩ := hm
  exact ⟨i, hs, hr s (inv_mul_cancel₀ (by positivity)), hi⟩

theorem radius_pos (i : P.menu.I) : 0 < P.menu.radius i :=
  P.positive.trans_le (P.menu.extent i).1

theorem radius_lt (i : P.menu.I) : P.menu.radius i < 1/2 :=
  (P.menu.extent i).2.trans_lt (P.buffer.trans P.inside)

end Protocol

/-- The table is a kernel on the true spins of this cell. Its proximity
to the target is an unconditional mean over the free critical state. -/
structure Allowed (P : Protocol ν p) (s : ℕ) where
  slot : P.menu.I
  applies : P.applicable s slot
  table : Pattern (P.domain s slot) → Law P.menu.A
  lower : ∀ x b, P.menu.floor / 2 ≤ (table x).mass b
  flip : ∀ x b, (table (reversePattern x)).mass (P.menu.flip b) = (table x).mass b
  near : (microscopic ν (P.domain s slot)).mean
    (fun x => (P.target s slot x).distance (table x)) ≤ P.menu.slack

namespace Allowed

variable {P : Protocol ν p} {i : P.menu.I}

/-- The initialization at any applicable scale is the exact target. -/
def initial (hi : P.applicable s i) : Allowed P s where
  slot := i
  applies := hi
  table := P.target s i
  lower _ _ := (half_le_self P.menu.pos.le).trans ((P.menu.rule i).sensor_regular.lower _ _)
  flip := (P.menu.rule i).rule_flip hi.2.2.1.1
  near := by simpa [Law.distance] using P.menu.room.le

variable (W : Allowed P s)

def copies := Instrument.copies s (Instrument.onPattern W.table)

include W in theorem pos : 0 < s := W.applies.1

theorem coefficient :
    Response.gain ν (s : ℝ)⁻¹ * P.L (Response.output W.table P.menu.mark) ∈
      Set.Icc P.menu.low P.K := W.applies.2.2.2 W.table W.near

theorem admissible :
    Instrument.Admissible ν (s : ℝ)⁻¹ P.r s (Reach.rate / 196) W.copies := by
  have := W.pos
  exact fun z b => StableAt.cellFactor W.applies.2.2.1 (by positivity)
    (inv_mul_cancel₀ (by positivity)) P.positive (P.menu.extent W.slot).1
    ((P.menu.extent W.slot).2.trans P.buffer.le) P.inside z W.table W.near b

theorem specification : FullSpecification W.copies ν := by
  have := W.pos
  refine fullSpecification_of_screens fun i E c => W.admissible.screens (by positivity)
    (inv_mul_cancel₀ (by positivity)) P.positive (P.width.trans (P.buffer.trans P.inside))
    ?_ W.applies.2.1 E c
  have := Reach.rate_pos
  positivity

end Allowed
end UniqueCFT.Report
end
