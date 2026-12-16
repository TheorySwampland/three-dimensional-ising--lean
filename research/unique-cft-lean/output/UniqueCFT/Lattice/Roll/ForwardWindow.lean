module

public import UniqueCFT.Lattice.Roll.ForwardBridge
public import UniqueCFT.Entropy.Curve.Lower
import Mathlib.Tactic.Linarith

/-! Actual folded cuts for the straight and circular contacts.
The radius can be chosen uniformly for every length and growth rate
obeying the same angular margin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric Real Entropy.Sweep

variable {η ρ d ψ x κ k h : ℝ} {U V : Set ℂ}

theorem Twin.windows (p : Twin η ρ U V) (hu : IsOpen U) (hv : IsOpen V) :
    Curve.Windows (ball 0 1) U V := by
  have hb : U ⊆ closedBall 0 16 := fun _ hz => mem_closedBall_zero_iff.mpr (p.first _ hz).2
  have hc : V ⊆ closedBall 0 16 := fun _ hz => mem_closedBall_zero_iff.mpr (p.second _ hz).2
  refine ⟨isOpen_ball,hu,hv,isBounded_ball,isBounded_closedBall.subset hb,
    isBounded_closedBall.subset hc,p.left.symm,p.right.symm,?_⟩
  exact disjoint_left.mpr fun z hz hw => by
    linarith only [(p.first _ hz).1,(p.second _ hw).1,p.pos]

theorem rear_disk (hd : d ∈ Icc (3/2) 3) (hx : |x| ≤ 1/32) :
    Disjoint (g x '' rear d ψ) (ball (0:ℂ) 1) :=
  disjoint_left.mpr fun _ hz hw =>
    (rear_external_image hd hx hz).not_ge (mem_ball_zero_iff.mp hw).le

theorem linear_twin (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3) (hκ : κ ∈ Ioc 0 1)
    (hx : x ∈ Ioc 0 (κ/2048)) (hh : h ≤ x/2) (hρ : ρ ∈ Ioc 0 (1/2000000))
    (hr : 40*ρ ≤ κ) : Twin (-(κ/8)) ρ (linear κ h) (g x '' rear d ψ) := by
  obtain ⟨hf,hb⟩ := linear_bent hd hp hκ hx hh
  have hx' : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; linarith only [hx.2,hκ.2]
  refine ⟨?_,hρ.1,hρ.2,?_,?_,?_,rear_disk hd hx'⟩
  · rw [abs_neg,abs_of_pos (div_pos hκ.1 (by norm_num))]
    linarith only [hκ.2]
  · exact fun z hz => ⟨by linarith only [hr,(hf _ hz).1],(hf z hz).2⟩
  · exact fun z hz => ⟨by linarith only [hr,(hb _ hz).1],(hb z hz).2⟩
  exact disjoint_left.mpr fun _ hz hw => hz.2 (ball_subset_closedBall hw)

theorem front_twin (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3) (hx : x ∈ Ioc 0 (1/32))
    (hk : 0 ≤ k) (hh : k+h ≤ x/2) (hρ : ρ ∈ Ioc 0 (1/2000000))
    (hr : 40*ρ ≤ x) : Twin (3*x/4) ρ (front d k h) (g (-x) '' rear d ψ) := by
  obtain ⟨hf,hb⟩ := front_bent hd hp hx hk hh
  have hx' : |-x| ≤ 1/32 := by rw [abs_neg,abs_of_pos hx.1]; exact hx.2
  refine ⟨?_,hρ.1,hρ.2,?_,?_,(forward_old_disk _ _ _).symm,rear_disk hd hx'⟩
  · rw [abs_of_pos (by linarith only [hx.1] : 0 < 3*x/4)]
    linarith only [hx.2]
  · exact fun z hz => ⟨by linarith only [hr,(hf _ hz).1],(hf z hz).2⟩
  exact fun z hz => ⟨by linarith only [hr,(hb _ hz).1],(hb z hz).2⟩

end UniqueCFT.Geometry.Roll
end
