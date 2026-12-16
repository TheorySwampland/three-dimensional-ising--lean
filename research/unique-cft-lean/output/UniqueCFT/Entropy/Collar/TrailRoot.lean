module

public import UniqueCFT.Entropy.Collar.Trail
public import UniqueCFT.Entropy.Repair.CapFrame
public import UniqueCFT.Entropy.Inner.Radial.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two angular readings are finite rooted increments of the
same moving history in the two normal frames. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Real Metric UniqueCFT.Entropy.Sweep.Inner Inner.Polygon
open scoped ComplexConjugate

variable {d r ψ φ M : ℝ} {S : Finset Site → ℝ}

private theorem trail_center (d ψ θ : ℝ) :
    rotation (Circle.exp (-(π/2)-ψ)) (orbit d θ) +
      -(rotation (Circle.exp (-(π/2)-ψ)) (orbit d ψ)) = Geometry.Roll.center d (ψ-θ) := by
  rw [turn,turn,sub_add_cancel,show -(π/2)-ψ+θ = -(π/2+(ψ-θ)) by ring]
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
      orbit_re,orbit_im,cos_neg,sin_neg,cos_add,sin_add,
      cos_pi_div_two,sin_pi_div_two,Geometry.Roll.center] <;> ring

theorem mem_trail (d r ψ : ℝ) (z : ℂ) :
    rotation (Circle.exp (-(π/2)-ψ)) z +
      -(rotation (Circle.exp (-(π/2)-ψ)) (orbit d ψ)) ∈ trail true d r ψ ↔
      z ∈ region d r 0 ψ := by
  rw [mem]
  constructor
  · rintro ⟨θ,hθ,ht⟩
    refine ⟨ψ-θ,⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩,?_⟩
    rw [← sub_sub_cancel ψ θ,← trail_center,ite_eq_left (rfl : true = true),dist_add_right,
      LinearIsometryEquiv.dist_map] at ht
    exact ht
  rintro ⟨θ,hθ,ht⟩
  refine ⟨ψ-θ,⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩,?_⟩
  rw [ite_eq_left (rfl : true = true),← trail_center,dist_add_right,LinearIsometryEquiv.dist_map]
  exact ht

private theorem trail_point (d r ψ φ : ℝ) :
    rotation (Circle.exp (-(π/2)-ψ)) (orbit d ψ + orbit r (ψ+(π-φ))) +
      -(rotation (Circle.exp (-(π/2)-ψ)) (orbit d ψ)) = capPoint r 0 φ := by
  rw [map_add,add_right_comm,add_neg_cancel,zero_add,turn,
    show -(π/2)-ψ+(ψ+(π-φ)) = π/2 - φ by ring]
  apply Complex.ext
  · rw [orbit_re,capPoint_re,cos_pi_div_two_sub,zero_add]
  rw [orbit_im,capPoint_im,sin_pi_div_two_sub]

theorem angular_trail_true (g : Gap d r) (hs : StripEntropy S M)
    (hψ : ψ ∈ Icc 0 (π/2)) (hφ : φ ∈ Icc 0 π) :
    angular S d r ψ φ = rootCost S (trail true d r ψ) (capPoint r 0 φ) := by
  rw [Repair.pressure_cap g S hψ hφ,← rootCost_eq_pressure hs.submod hs.site (window d r 0 ψ),
    ← trail_point d r ψ φ,rootCost_motion S _ _ (mem_trail d r ψ)]

theorem angular_trail (g : Gap d r) (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hψ : ψ ∈ Icc 0 (π/2)) (hφ : φ ∈ Icc 0 π) (i : Bool) :
    angular S d r ψ (if i then φ else π-φ) = rootCost S (trail i d r ψ) (capPoint r 0 φ) := by
  cases i
  · have hp : π-φ ∈ Icc (0 : ℝ) π := ⟨sub_nonneg.mpr hφ.2, sub_le_self _ hφ.1⟩
    have he (w : ℂ) : ((1:Circle):ℂ)*conj w ∈ trail true d r ψ ↔ w ∈ trail false d r ψ := by
      simp [trail]
    have hx : ((1:Circle):ℂ)*conj (capPoint r 0 φ) = capPoint r 0 (π-φ) := by
      apply Complex.ext <;> simp [capPoint]
    change angular S d r ψ (π-φ) = _
    rw [angular_trail_true g hs hψ hp,← hx,rootCost_reflect hf 1 he]
  exact angular_trail_true g hs hψ hφ

end UniqueCFT.Entropy.Sweep.ArcLoop
end
