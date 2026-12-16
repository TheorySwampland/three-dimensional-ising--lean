module

public import UniqueCFT.Model.Loop.Splice.Channel
public import UniqueCFT.Model.Loop.GuardFlex
public import UniqueCFT.Lattice.Loop.Splice.WallFlex
import Mathlib.Tactic.Linarith

/-! Both perpendicular stations admit outer regularity by moving the
two straight tubes independently. The selected central channel then
opens the four surrounding domains, leaving at most the hole frontier
between a true wing and its geometric representative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Wall

open Set Metric Narrow Curve Pulse GNS.Spectrum Inner.Saturation
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {ξ t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p ξ μ} {hR : IsWightmanReconstruction μ R}
    {g : Anchor.Bend} {r b L ρ δ c x y : ℝ}
    (w : Wall g r b L ρ δ)

theorem station_windows (k : ℕ) :
    Windows (w.rail.base k) (w.rail.piece false k) (w.rail.piece true k) := by
  have hl : 0 ≤ 3*ρ := mul_nonneg (by norm_num) w.base.radius.le
  have hw := (Windows.arm ρ hl hl).frame (twist (branch k)) (mark r ρ (branch k))
  change Windows (go r ρ (branch k) ⁻¹' ball 0 ρ) _ _ at hw
  rw [go_disk] at hw
  exact hw

theorem station_regular (h : FixedArmLimit hμ hR α t) (k : ℕ) :
    RegularUnions (planeNet (completedGround hμ hR).net)
      (w.rail.base k) (w.rail.piece false k) (w.rail.piece true k) := by
  have hl : 0 ≤ 3*ρ := mul_nonneg (by norm_num) w.base.radius.le
  have hw := h.outer_arms w.base.radius hl hl (twist (branch k)) (mark r ρ (branch k))
  change RegularUnions _ (go r ρ (branch k) ⁻¹' ball 0 ρ) _ _ at hw
  rw [go_disk] at hw
  exact hw

theorem inner_base (k : ℕ) : w.rail.gate.inner.base k = w.rail.base k :=
  (w.station_windows k).base.interior_eq

theorem inner_piece (i : Bool) (k : ℕ) : w.rail.gate.inner.piece i k = w.rail.piece i k := by
  cases i
  · exact (w.station_windows k).left.interior_eq
  exact (w.station_windows k).right.interior_eq

private theorem wing_bound (i : Bool) : Bornology.IsBounded (w.rail.gate.inner.wing i) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨w.rail.R,?_⟩
  intro z hz
  have hm : z ∈ w.rail.wing i := interior_subset hz
  linarith only [w.support_bound hm.1,w.rail.positive]

private theorem wing_seam (i : Bool) :
    CurveCover (w.rail.gate.inner.wing i \
      (w.rail.gate.inner.openedBase (ball 0 r) ∪ (if i then w.V else w.U))) := by
  apply (hole_curve r ρ).mono
  rintro z ⟨hz,hn⟩
  have hm : z ∈ w.rail.wing i := interior_subset hz
  have hb : z ∈ ball (0:ℂ) r \ hole r ρ := by
    rcases hm.1 with (hu|hv)|ha
    · cases i
      · exact (hn (.inr hu)).elim
      have hi : 0 < -line r z := hm.2.2
      exact (not_lt_of_ge (w.inlet z hu).le (neg_pos.mp hi)).elim
    · cases i
      · have hi : 0 < line r z := hm.2.2
        exact (not_lt_of_ge (w.outlet z hv).le hi).elim
      exact (hn (.inr hv)).elim
    exact ha
  have ht : z ∈ closure (interior (hole r ρ)) :=
    by_contra fun h => hn (.inl ⟨hb.1,h⟩)
  exact ⟨closure_mono interior_subset ht,fun h => hb.2 (interior_subset h)⟩

theorem gate_opening_raw (h : FixedArmLimit hμ hR α t) (hc : 0 < c)
    (hp : Prepared (planeNet (completedGround hμ hR).net) r c ρ)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 r) w.U w.V) :
    LineCut.GateOpening (planeNet (completedGround hμ hR).net) w.rail := by
  have hw (k : ℕ) : Windows (w.rail.gate.inner.base k)
      (w.rail.gate.inner.piece false k) (w.rail.gate.inner.piece true k) := by
    rw [w.inner_base,w.inner_piece,w.inner_piece]
    exact w.station_windows k
  have hr (k : ℕ) : RegularUnions (planeNet (completedGround hμ hR).net)
      (w.rail.gate.inner.base k) (w.rail.gate.inner.piece false k)
      (w.rail.gate.inner.piece true k) := by
    rw [w.inner_base,w.inner_piece,w.inner_piece]
    exact w.station_regular h k
  obtain ⟨ha,hb⟩ := GNS.gate_exact w.base.valid.cuts.inner
    (w.base.regions.boundary w.base.rim) (fun k _ => hw k) (fun k _ => hr k)
  refine ⟨ha,hb,?_⟩
  have hW : Windows w.rail.B w.rail.U w.rail.V := w.windows
  rw [hW.base.interior_eq,hW.left.interior_eq,hW.right.interior_eq]
  have hi : closure (interior (hole r ρ)) ⊆ ball (0:ℂ) r :=
    (closure_minimal (interior_subset.trans sdiff_subset) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith only [w.base.radius]))
  exact ⟨w.wing_bound,w.wing_seam false,w.wing_seam true,hp.1,hp.2.unions w.windows
    (ball_subset_ball (by linarith only [hc])) hi he,he⟩

theorem gate_opening (H : w.rail.Bend x y) (h : FixedArmLimit hμ hR α t)
    (_ha : AtRadius ν t (GNS.unitContact hμ hR) ρ) (hc : 0 < c)
    (hp : Prepared (planeNet (completedGround hμ hR).net) r c ρ)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 r) w.U w.V) :
    LineCut.GateOpening (planeNet (completedGround hμ hR).net) (w.rail.flex H) :=
  (w.gate_opening_raw h hc hp he).flex H

end UniqueCFT.Entropy.Sweep.Splice.Wall
end
