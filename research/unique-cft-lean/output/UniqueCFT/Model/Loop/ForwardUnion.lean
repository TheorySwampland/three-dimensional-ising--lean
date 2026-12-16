module

public import UniqueCFT.Model.Loop.ForwardFee
public import UniqueCFT.Model.Loop.ForwardRear
public import UniqueCFT.Model.Loop.ForwardExact
public import UniqueCFT.Model.Loop.ExactUnion
public import UniqueCFT.Lattice.Roll.ForwardCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact duality with both physical wings present. Enlarge the rear
to a region that contracts together with the front. The two terminal
disks on the resulting cut give a finite fee for removing the extra
part, with the front held fixed as the testing algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Metric Real Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum Geometry.Roll
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {d κ ψ x b k η ρ : ℝ} {A U V : Set ℂ} (h : FixedArmLimit hμ hR α t)

include h

theorem exact_pivot (ho : IsOpen A)
    (hb : Bornology.IsBounded (A \ closedBall 0 1)) (hi : Curve.Inset A pivot) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (ball 0 1 ∪ (A \ closedBall 0 1)) := by
  have hu := (isBounded_closedBall.union hb).subset
    (show A ⊆ closedBall 0 1 ∪ A \ closedBall 0 1 by
      intro z hz
      by_cases he : z ∈ closedBall 0 1
      · exact Or.inl he
      exact Or.inr ⟨hz,he⟩)
  have hn : (ball (0:ℂ) 1 ∪ A).Nonempty :=
    (nonempty_ball.mpr (zero_lt_one : (0:ℝ)<1)).mono subset_union_left
  have he := h.exact_inset (isOpen_ball.union ho) (isBounded_ball.union hu) hn
    (inset_union pivot_disk hi)
  refine GNS.exact_fill hμ hR (isOpen_ball.union (ho.sdiff isClosed_closedBall))
    (isOpen_ball.union ho) (union_subset_union Subset.rfl sdiff_subset) he
    ((Narrow.CurveCover.sphere 0 1).mono ?_)
  rintro z ⟨hz,hz'⟩
  have hl : z ∉ ball 0 1 := fun hh => hz' (Or.inl hh)
  have hw := hz.resolve_left hl
  have hh : z ∈ closedBall 0 1 := by_contra fun hm => hz' (Or.inr ⟨hw,hm⟩)
  exact mem_sphere.mpr ((mem_closedBall.mp hh).antisymm
    (le_of_not_gt fun hm => hl (mem_ball.mpr hm)))

theorem exact_twin (hα : 0 < α) (hc : Twin η ρ U V) (hu : IsOpen U) (hv : IsOpen V)
    (cu : Narrow.CurveCover (frontier U))
    (ht : Curve.Exact (planeNet (completedGround hμ hR).net) (ball 0 1 ∪ V))
    (ho : IsOpen A) (he : U = A \ closedBall 0 1) (hi : Curve.Inset A pivot) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (ball 0 1 ∪ U ∪ V) := by
  obtain ⟨φ,hφ,hg⟩ := h.extract hα
  obtain ⟨σ,hσ,hs,ha⟩ := twin_radius hg hc.pos
  have hc' := hc.with_skirt hσ (by linarith only [hσ.1,hs])
  have hw := hc'.windows hu (skirt_open _ _)
  have hf := (h.subsequence hφ).twin_fee hc' hu (skirt_open _ _) ha
  rw [Curve.charge_symm (GNS.vacuum_information R).unit (GNS.completed_local hμ hR) hw] at hf
  have hm := mask_inset hc.tilt hc.small
  have hd := h.exact_pivot (mask_open η ρ) (skirt_bounded η ρ) hm
  rw [union_right_comm]
  refine GNS.exact_union_of_frontier hμ hR hw.symm hv (hc.enlarge hv) cu hd ?_ ht hf
  have hh : (Geometry.Roll.mask η ρ ∪ A) \ closedBall 0 1 = skirt η ρ ∪ U := by
    rw [union_sdiff_distrib,← he]
    rfl
  have hb : Bornology.IsBounded ((Geometry.Roll.mask η ρ ∪ A) \ closedBall 0 1) :=
    hh.symm ▸ (hw.right_bound.union hw.left_bound)
  have hx := h.exact_pivot ((mask_open η ρ).union ho) hb (inset_union hm hi)
  rw [hh,← union_assoc] at hx
  exact hx

theorem exact_roll (hα : 0 < α) (hd : d ∈ Icc (3/2) 3) (hp : ψ ∈ Ioc 0 (2*π/3))
    (hx : x ∈ Ioc 0 (1/32)) (hk : 0 ≤ k) (hb : 0 ≤ b) (he : k+b ≤ x/2) :
    Curve.Exact (planeNet (completedGround hμ hR).net)
      (ball 0 1 ∪ front d k b ∪ g (-x) '' rear d ψ) := by
  obtain ⟨φ,_,hg⟩ := h.extract hα
  obtain ⟨ρ,hρ,hr,_⟩ := twin_radius hg hx.1
  have hc := front_twin hd hp.2 hx hk he hρ hr
  have hx' : |-x| ≤ 1/32 := by rw [abs_neg,abs_of_pos hx.1]; exact hx.2
  have hd' : 0 < d := by linarith only [hd.1]
  exact h.exact_twin hα hc (open_front _ _ _) (image_rear_open hd hx' ψ)
    (front_curve hd' ⟨hk,by linarith only [he,hb,hx.2]⟩ hb)
    (h.exact_rear hd ⟨hp.1,by linarith only [hp.2,pi_pos]⟩ hx')
    (drift_open _ _ _) rfl (front_pivot hd' hk (by linarith only [he,hk,hx.2]))

theorem exact_straight (hα : 0 < α) (hd : d ∈ Icc (3/2) 3) (hp : ψ ∈ Ioc 0 (2*π/3))
    (hκ : κ ∈ Ioc 0 1) (hx : x ∈ Ioc 0 (κ/2048)) (hb : b ∈ Icc 0 (x/2)) :
    Curve.Exact (planeNet (completedGround hμ hR).net)
      (ball 0 1 ∪ linear κ b ∪ g x '' rear d ψ) := by
  obtain ⟨φ,_,hg⟩ := h.extract hα
  obtain ⟨ρ,hρ,hr,_⟩ := twin_radius hg hκ.1
  have hc := linear_twin hd hp.2 hκ hx hb.2 hρ hr
  have hx' : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; linarith only [hx.2,hκ.2]
  exact h.exact_twin (A := linearSweep κ b) hα hc (open_linear _ _) (image_rear_open hd hx' ψ)
    (linear_curve ⟨hκ.1.le,hκ.2⟩ ⟨hb.1,by linarith only [hb.2,hx.2,hκ.2]⟩)
    (h.exact_rear hd ⟨hp.1,by linarith only [hp.2,pi_pos]⟩ hx')
    (by rw [drift_linear]; exact drift_open _ _ _) rfl
    (linear_pivot hκ.2 (by linarith only [hb.2,hx.2,hκ.2]))

end UniqueCFT.FixedArmLimit
end
