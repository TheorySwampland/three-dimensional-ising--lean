module

public import UniqueCFT.Model.Loop.MixedAnnulus
public import UniqueCFT.Model.Loop.CommonExterior
public import UniqueCFT.Model.Loop.Annular
import Mathlib.Tactic.Linarith

/-! The exterior duality needed for the common-record transfer holds
at all sufficiently large truncations, by inserting one exact annulus
at each radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Narrow Real Set Metric Filter Bornology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P X T : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem exterior_dual (hp : Curve.Region P) (hx : Curve.Region X) (ht : Curve.Region T)
    (hd : Disjoint P (T ∪ X))
    (he : Curve.MixedExact (planeNet (completedGround hμ hR).net)
      (GNS.diagonal hμ hR) (X ∪ T) P) :
    Curve.Gate.ExteriorDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) P X T := by
  obtain ⟨Δ,hs⟩ := h.scale
  have hb := hx.union ht
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp (hb.bounded.union hp.bounded).closure
  have hball (r : ℝ) : Curve.Region (ball (0:ℂ) r) :=
    ⟨isOpen_ball,isBounded_ball,(CurveCover.sphere _ _).mono frontier_ball_subset_sphere⟩
  have hb' : Disjoint (X ∪ T) P := by rw [union_comm X T]; exact hd.symm
  unfold Curve.Gate.ExteriorDual
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (max 0 (4*C)))] with n hn
  obtain ⟨hn',hc⟩ := max_lt_iff.mp hn
  obtain ⟨d,hd',ha⟩ := GNS.exact_annulus hμ hR hs hn'
  have hpos : 0 < d := by linarith only [hd'.1,hn']
  have hi : closure (ball (0:ℂ) d) ⊆ ball 0 (n:ℝ) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith only [hn',hd'.2]))
  have hj : closure (X ∪ T ∪ P) ⊆ ball 0 d :=
    fun x hx => mem_ball_zero_iff.mpr ((hC x hx).trans_lt (by linarith only [hc,hd'.1]))
  have hv := GNS.exact_inset hμ hR hs isOpen_ball isBounded_ball (nonempty_ball.mpr hpos)
    (Curve.Inset.disk (c := (0:ℂ)) hpos)
  rw [show P ∪ T ∪ X = X ∪ T ∪ P by ac_rfl]
  have hring : Curve.Exact (planeNet (completedGround hμ hR).net)
      (ball 0 (n:ℝ) \ closure (ball 0 d)) := by rwa [closure_ball _ hpos.ne']
  exact GNS.mixed_annulus hμ hR (hball d) (hball n) hb hp hb'
    (nonempty_ball.mpr hpos) hi hj hv hring he

theorem exterior_transfer_of_exact (hp : Curve.Region P) (hx : Curve.Region X) (ht : Curve.Region T)
    (hd : Disjoint P (T ∪ X)) (hg : Disjoint T X)
    (hs : Disjoint (closure T) (closure (closure (P ∪ T ∪ X))ᶜ))
    (he : Curve.MixedExact (planeNet (completedGround hμ hR).net)
      (GNS.diagonal hμ hR) (X ∪ T) P) :
    Curve.Converges (fun n => Curve.exteriorRead (Pinned.regionProfile (planeLaw ν))
      (exp (t n)) P X T)
      (chargeAt (GNS.vacuum R) (GNS.diagonal hμ hR P)
        (join (GNS.diagonal hμ hR P) (GNS.diagonal hμ hR T))
        (planeNet (completedGround hμ hR).net (closure (P ∪ T ∪ X))ᶜ)) :=
  h.exterior_transfer hp hx ht hd hg hs (h.exterior_dual hp hx ht hd he)

end UniqueCFT.FixedArmLimit
end
