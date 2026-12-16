module

public import UniqueCFT.Geometry.Roll.ForwardMap
public import UniqueCFT.Entropy.Contact.Fractional
public import UniqueCFT.Entropy.Contact.Seam
public import UniqueCFT.Entropy.Curve.Reading
public import UniqueCFT.Entropy.Pulse.Platform
import Mathlib.Tactic.Linarith

/-! A single fractional linear change of frame fixes the central disk,
maps the positive displacement of the rear wing onto its negative
displacement, and carries the shrinking front into the rolling front.
Only then is monotonicity in the active wing used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Geometry.Roll Set Real Metric
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {x d h ψ κ : ℝ} {U V : Set ℂ}

theorem automorphism_charge (hf : PlanarFractional Ω M) (hΩ : ‖Ω‖ = 1)
    (hx : |x| < 1) (hu : IsOpen U) (hv : IsOpen V)
    (hU : Bornology.IsBounded U) (hV : Bornology.IsBounded V)
    (hd : ∀ z ∈ closure (ball 0 1 ∪ U ∪ V), 1+(x:ℂ)*z ≠ 0) :
    charge Ω M (ball 0 1) (g x '' U) (g x '' V) = charge Ω M (ball 0 1) U V := by
  have hh : (1:ℂ)*1-x*x ≠ 0 := by
    rw [one_mul,← sq]
    exact_mod_cast (unit_gap hx).ne'
  have h := hf.charge hΩ hh isOpen_ball hu hv isBounded_ball hU hV
    (fun z hz => by rw [add_comm]; exact hd z hz)
  have he : (fun z : ℂ => (1*z+x)/(x*z+1)) = g x := by
    funext z
    rw [one_mul,add_comm _ (1:ℂ)]
    rfl
  dsimp only at h
  rw [he,g_disk hx] at h
  exact h

theorem charge_le_front (hf : PlanarFractional Ω M) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3) (hκ : κ ∈ Ioc 0 1)
    (hx : x ∈ Ioc 0 (κ/2048)) (hh : h ≤ x/2) :
    charge Ω M (ball 0 1) (linear κ h) (g x '' rear d ψ) ≤
      charge Ω M (ball 0 1) (front d 0 h) (g (-x) '' rear d ψ) := by
  have hx' : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; linarith only [hx.2,hκ.2]
  have ha := disk_param hκ.2 hx
  have hr := (rewind_bound hx.1.le).trans (show 2*x ≤ κ/1024 by linarith only [hx.2])
  have hb := image_rear_bound hd hx' ψ
  have hu : linear κ h ⊆ closedBall 0 16 :=
    (linear_ball hκ.1.le).trans ((ball_subset_ball (by linarith only [hh,ha.2])).trans
      ball_subset_closedBall)
  have he : closure (ball 0 1 ∪ linear κ h ∪ (g x '' rear d ψ)) ⊆ closedBall 0 16 :=
    closure_minimal (union_subset (union_subset (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num))) hu) hb) isClosed_closedBall
  have hyp : |rewind x| < 1 := by linarith only [hr,hκ.2]
  have eq := automorphism_charge hf hΩ hyp (open_linear κ h) (image_rear_open hd hx' ψ)
    (isBounded_closedBall.subset hu) (isBounded_closedBall.subset hb)
    (fun _ hz => rewind_den hκ.2 hx (he hz))
  rw [← eq,rewind_rear hd hκ.2 hx]
  have hsep := front_rear_disjoint (h := h) hd hp ha (le_refl 0) (by rwa [zero_add])
  have hbase := hm.locality (rear_old_disk (ψ := ψ) hd ha)
  have hsub := forward_image (by linarith only [hd.1] : 1 ≤ d) hκ.1 hκ.2 hr
    (show h ≤ κ/128 by linarith only [hh,hx.2,hκ.1])
  exact chargeAt_le_of_interval hΩ le_rfl (join_mono le_rfl (hm.isotone hsub))
    hbase (hbase.join_left (hm.locality hsep))

end UniqueCFT.Entropy.Sweep.Curve
end
