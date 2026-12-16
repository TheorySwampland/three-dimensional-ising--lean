module

public import UniqueCFT.Entropy.Roll.LinearTrail
public import UniqueCFT.Entropy.Roll.LinearRotate
public import UniqueCFT.Entropy.Collar.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The physical height and arc radius are measured in units of the
initial active radius. A disk in the fixed probe pays no conditional
information and removes the ambiguity on its boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Set Metric Real Geometry.Roll ArcLoop
open Geometry.Roll.Linear (Run)

variable {x κ d ψ s δ N R r ℓ M : ℝ} {z : ℂ} {S : Finset Site → ℝ}

theorem magnify_linear (hn : 0 < N) (hr : 0 < r) (κ ℓ : ℝ) :
    magnify (N*r) (linearSweep κ (ℓ/r)) = Geometry.Roll.Linear.swept (N*r) κ (N*ℓ) := by
  have hp := mul_pos hn hr
  apply Guard.magnify_eq hp
  intro z
  have he := Geometry.Collar.Probe.scaled_swept
    (z := z) (R := 1) (h := ℓ/r) (κ := κ) hp
  rw [mul_one,mul_assoc,mul_div_cancel₀ _ hr.ne'] at he
  exact he

theorem scale_center (k d θ : ℝ) : k • center d θ = center (k*d) θ := by
  apply Complex.ext <;> simp [Geometry.Roll.center] <;> ring

theorem normalized_history (hn : 0 < N) (hr : 0 < r) (hc : RearCover x δ)
    (hd : (R+r)/r ∈ Icc (3/2) 3) (hp : ψ ∈ Icc (3*π/8) (π/2))
    (hk : κ ∈ Ioo 0 1) (hs : 0 < s) (hu : 3*(s/r) ≤ δ)
    (hz : z ∈ trail true (N*R+N*r) (N*(r-κ*s)) ψ) :
    z+((N*s:ℝ):ℂ) ∈ Geometry.Roll.Linear.swept (N*r) κ (N*s) ∪
      magnify (N*r) (extendedRear x ((R+r)/r) ψ) := by
  have hN := mul_pos hn hr
  let w := (N*r)⁻¹ • z
  have he : (N*r) • w = z := smul_inv_smul₀ hN.ne' _
  have hs' : (N*r)*(s/r) = N*s := by rw [mul_assoc,mul_div_cancel₀ _ hr.ne']
  have ht : w ∈ trail true ((R+r)/r) (1-κ*(s/r)) ψ := by
    obtain ⟨θ,hθ,hh⟩ := hz
    change dist z (center (N*R+N*r) θ) < N*(r-κ*s) at hh
    refine ⟨θ,hθ,?_⟩
    change dist w (center ((R+r)/r) θ) < 1-κ*(s/r)
    rw [← mul_lt_mul_iff_right₀ hN,← Real.norm_of_nonneg hN.le,
      ← dist_smul₀,he,scale_center,Real.norm_of_nonneg hN.le,
      show N*r*((R+r)/r) = N*R+N*r by field_simp,
      show N*r*(1-κ*(s/r)) = N*(r-κ*s) by field_simp]
    exact hh
  have hw : (N*r) • (w+((s/r:ℝ):ℂ)) = z+((N*s:ℝ):ℂ) := by
    rw [smul_add,he,Complex.real_smul,← Complex.ofReal_mul,hs']
  rw [← magnify_linear hn hr,← hw]
  rcases trail_unit hc hd hp hk (div_pos hs hr) hu ht with h₁|h₂
  · exact Or.inl (mem_image_of_mem _ h₁)
  exact Or.inr (mem_image_of_mem _ h₂)

theorem normalized_separation (hn : 0 < N) (hr : 0 < r)
    (hd : d ∈ Icc (3/2) 3) (hp : ψ ∈ Icc (3*π/8) (π/2))
    (hk : κ ∈ Ioo 0 1) (hx : x ∈ Ioc 0 (κ/2048)) (ℓ : ℝ) :
    Disjoint (Geometry.Roll.Linear.swept (N*r) κ (N*ℓ) \ closedBall 0 (N*r))
      (magnify (N*r) (extendedRear x d ψ)) := by
  have hN := mul_pos hn hr
  have hu := magnify_strip hN (linearSweep κ (ℓ/r)) 1
  rw [mul_one,magnify_linear hn hr] at hu
  rw [← hu]
  apply Curve.scaled_disjoint hN
  have hg := linear_gap (h := ℓ/r) (ψ := ψ) hd (by linarith only [hp.2,pi_pos])
    (show κ ∈ Ioc 0 1 from ⟨hk.1,hk.2.le⟩) hx
  exact disjoint_union_right.mpr ⟨disjoint_sdiff_left,hg.mono subset_closure subset_closure⟩

end UniqueCFT.Entropy.Sweep.Roll
end
