module

public import UniqueCFT.Entropy.Pulse.Short.Box
public import UniqueCFT.Entropy.Pulse.Short.Straight
public import UniqueCFT.Geometry.Wedge.Boost

/-! Bounding a finite detector against the moved opposite rail in a
boosted frame. The entire second rail lies in the development of the
open exterior. No duality for a nonsmooth profile is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open Filter Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R : ℝ}

/-- Vacuum-preserving covariance of open spacetime regions under boosts. -/
def Boosts (Ω : H) (N : Net H) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ U : Motion H, U Ω = Ω ∧
    ∀ S, IsOpen S → conjugate U (N.alg S) = N.alg (boost r '' S)

variable {C : ℝ}

theorem ExteriorBound.frame (h : ExteriorBound Ω (planeNet N) C)
    (hΩ : ‖Ω‖ = 1) (hl : Sweep.PlanarLocal (planeNet N)) (hb : Boosts Ω N)
    {x y ℓ t d r L : ℝ} (hc : 0 ≤ C) (hr : 0 < r) (hd : 0 < d)
    (hℓ : 0 < ℓ) (ht : 0 < t) (hL : max ℓ t ≤ L)
    {P Q : Set Point} (hp : IsOpen P) (hq : IsOpen Q)
    (hi : boost r '' P ⊆ develop (lineBox x y ℓ t))
    (ho : boost r '' Q ⊆ develop ((closure (lineBox (x-d) (y-d) (ℓ+2*d) (t+2*d)))ᶜ))
    {F : VonNeumannAlgebra H} (hf : Factor F) (hx : F ≤ N.alg P) :
    mutualInfo Ω F (N.alg Q) ≤ C * (1 + L/d) := by
  obtain ⟨U, hu, hu'⟩ := hb r hr
  let W := (closure (lineBox (x-d) (y-d) (ℓ+2*d) (t+2*d)))ᶜ
  have hi' : conjugate U F ≤ planeNet N (lineBox x y ℓ t) := by
    rw [planeNet_open N (isOpen_lineBox _ _ _ _)]
    exact (conjugate_mono U hx).trans ((hu' _ hp).le.trans (N.mono hi))
  have ho' : conjugate U (N.alg Q) ≤ planeNet N W := by
    rw [hu' Q hq, planeNet_open _ (show IsOpen W from isClosed_closure.isOpen_compl)]
    exact N.mono ho
  have ha := (hl.locality (lineBox_disjoint x y ℓ t hd)).mono hi' le_rfl
  rw [← mutualInfo_conjugate U hΩ, hu]
  refine ((hf.conjugate U).mutual_mono hΩ ho' ha).trans ?_
  exact (h x y ℓ t d hℓ ht hd (hf.conjugate U) hi').trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right hL hd.le)) hc)

end UniqueCFT.Entropy.Pulse.Short
end
