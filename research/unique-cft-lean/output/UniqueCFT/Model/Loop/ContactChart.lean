module

public import UniqueCFT.Conformal.Loop.ContactFamily
public import UniqueCFT.Model.Loop.ContactOpeningFlex
public import UniqueCFT.Model.Loop.ContactSmooth
public import UniqueCFT.Model.Loop.ContactExact
public import UniqueCFT.Model.Loop.AdmittedJump
import Mathlib.Tactic.Linarith

/-!
Choose the first cut on a rational parameter interval. Its countable
exception is independent of the set of radii permitted for the second
cut. This permits translating the physical column after the relative
width has been chosen.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set MeasureTheory Pulse GNS.Spectrum Curve LineCut
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {m q : ℝ} {both : Bool} {F G : ℝ → ℝ → Set ℂ}
    {allowed : ℝ → Prop} {c : Chart}

theorem Board.child (b : Board) (h : FixedArmLimit hμ hR α t)
    (ha : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), allowed u) (hp : allowed b.ρ) (k : ℕ) :
    RegularBridge allowed
      (Gate.Admitted (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR))
      (b.base k) (b.refined false k) (b.refined true k) := by
  unfold base refined
  split
  · exact tight_admitted h ha ⟨b.lower,b.lower_le⟩ b.pos b.tiny _ _
  exact outer_regular b.pos hp

namespace SweepShape

variable (w : SweepShape F G m both) (h : FixedArmLimit hμ hR α t)
    (hc : c.Good m)

include h

theorem gate_opening (hq : q ∈ Icc (c.l:ℝ) c.u)
    (he : CutExact (planeNet (completedGround hμ hR).net) (F 1 q) (G 1 q)) :
    GateOpening (planeNet (completedGround hμ hR).net) (w.line hc hq) := by
  have hw := (w.contact q (unit_range (hc.2 q hq).1).toGap).windows
  have hb := w.thresholds hc hq
  have hp : 0 < c.width q := hb.1.pos.trans (hb.1.lt.trans hb.2.1)
  exact (w.board hc hq).opening_flex h hp hb.1 (w.valid hc hq) (w.regions hc hq) hw he

include w hc in
theorem chart_recovery :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ q ∈ Ioo (c.l:ℝ) c.u, q ∉ Z →
      CutExact (planeNet (completedGround hμ hR).net) (F 1 q) (G 1 q) →
      ∀ allowed : ℝ → Prop, (∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), allowed u) →
      allowed (q+c.k) →
      RegularBridge allowed
        (Gate.Admitted (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR))
        (F 1 q ∩ G 1 q) (F 1 q \ closure (G 1 q)) (G 1 q \ closure (F 1 q)) := by
  obtain ⟨Z,hZ,hg⟩ := h.countable_admitted (P := w.family hc) (f := fun _ => 1)
    hc.1 (fun _ _ => one_pos) (w.family_valid hc) (w.family_regions hc) (w.family_motion hc)
  refine ⟨Z,hZ,?_⟩
  intro q hq hz he allowed ha hp
  have hi := Ioo_subset_Icc_self hq
  have hr := hg q hq hz
  rw [w.family_eq hc hi] at hr
  obtain ⟨C,_,hC,hD⟩ := hr (w.seam hc hi) (w.gate_opening h hc hi he)
  exact (w.valid hc hi).regularWith (w.seam hc hi) (w.regions hc hi) hC hD
    (fun k _ => (w.board hc hi).child h ha hp k)

include w in
theorem recovery :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ q ∈ Ioo (1/4 : ℝ) (2/3), q ∉ Z →
      CutExact (planeNet (completedGround hμ hR).net) (F 1 q) (G 1 q) →
      ∀ allowed : ℝ → Prop, (∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), allowed u) →
      (∀ z : ℚ, 0 < q+z → allowed (q+z)) →
      RegularBridge allowed
        (Gate.Admitted (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR))
        (F 1 q ∩ G 1 q) (F 1 q \ closure (G 1 q)) (G 1 q \ closure (F 1 q)) := by
  choose Z hZ hgood using fun c : {c : Chart // c.Good m} => w.chart_recovery h c.2
  refine ⟨⋃ c, Z c,countable_iUnion hZ,?_⟩
  intro q hq hz he allowed ha hp
  obtain ⟨c,hc,ht⟩ := exists_chart m hq
  have hi := (hc.2 q (Ioo_subset_Icc_self ht)).2.1
  exact hgood ⟨c,hc⟩ q ht (fun hn => hz (mem_iUnion.mpr ⟨_,hn⟩)) he allowed ha (hp c.k hi)

end SweepShape
end UniqueCFT.Entropy.Sweep.ArcLoop
end
