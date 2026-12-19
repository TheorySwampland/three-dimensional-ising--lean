module

public import StressTensor.IsingIII.RealTime.Transverse.Existence
public import StressTensor.IsingIII.RealTime.Schur.Wedge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One direction and a uniform time margin for every point of a compact
set in a moved magnetic wedge. The normal coordinate is expressed in
the sampling convention (x₁,x₂), with x₁ the first wedge axis. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Transverse

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Planar Wick.Locality
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join planar lift_planar)
open scoped InnerProductSpace ComplexConjugate Topology

attribute [local instance] Wick.plane_le

open UniqueCFT.Geometry Metric

/-- Outward normal of the rotated right wedge in sampling coordinates. -/
def normal (e : Circle) : Circle :=
  ⟨-Complex.I * (e : ℂ), by
    change -Complex.I * (e : ℂ) ∈ sphere (0 : ℂ) 1
    rw [mem_sphere, dist_zero_right, norm_mul, norm_neg, Complex.norm_I, Circle.norm_coe, one_mul]⟩

theorem normal_height (e : Circle) (x : Point 2) :
    heightAt (normal e) x = (e : ℂ).im * x 2 - (e : ℂ).re * x 1 := by
  change ((-Complex.I * (e : ℂ)) * Complex.mk (x 1) (x 2)).im = _
  rw [Complex.mul_im, neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.neg_im, Complex.I_mul_im]
  dsimp only
  ring

theorem motion_time (e : Circle) (b x : Point 2) :
    Schur.motion e b x 0 = x 0 + b 0 := by
  change (Matrix.mulVec (SpatialRotation.matrix e) x) 0 + b 0 = _
  simp [SpatialRotation.matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem motion_height (e : Circle) (b x : Point 2) :
    heightAt (normal e) (Schur.motion e b x) = heightAt (normal e) b - x 1 := by
  rw [normal_height, normal_height]
  change (e : ℂ).im * ((Matrix.mulVec (SpatialRotation.matrix e) x) 2 + b 2) -
    (e : ℂ).re * ((Matrix.mulVec (SpatialRotation.matrix e) x) 1 + b 1) = _
  simp [SpatialRotation.matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  linarith only [congrArg (· * x 1) (SpatialRotation.length e)]

variable {e : Circle} {b q : Point 2} {s ρ : ℝ} {o : ℂ}

theorem region_height (hq : q ∈ Schur.region e b) :
    heightAt (normal e) q + |q 0 - b 0| < heightAt (normal e) b := by
  obtain ⟨x,hx,rfl⟩ := hq
  have ht : |x 0| < x 1 := Modular.Bisognano.wedge_mem.mp hx
  rw [motion_height, motion_time, add_sub_cancel_right]
  linarith only [ht]

theorem opposite_height (hq : q ∈ Schur.opposite e b) :
    heightAt (normal e) b + |q 0 - b 0| < heightAt (normal e) q := by
  obtain ⟨x,hx,rfl⟩ := hq
  change Diamond.nullFrame x ∈ Wedge.opposite 0 at hx
  rw [Wedge.opposite, Set.mem_preimage, neg_zero] at hx
  change Wedge.reflect (Diamond.nullFrame x) ∈ Wedge.region (Wedge.const 0) at hx
  rw [Wedge.region_const] at hx
  change 0 < -(x 1 - x 0) ∧ 0 < -(x 1 + x 0) at hx
  have ht : |x 0| < -(x 1) := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [motion_height, motion_time, add_sub_cancel_right]
  linarith only [ht]

theorem section_height (e : Circle) (t : ℝ) (y : Place) :
    heightAt e (join t y) = height e (planar y) := by
  change height e (Complex.mk (join t y (0 : Fin 2).succ) (join t y (1 : Fin 2).succ)) = _
  simp only [Diamond.Domain.Magnetic.Plane.join_succ]
  congr 1
  apply Complex.ext <;> simp [planar]

theorem disk_margin (hρ : 0 < ρ)
    (hd : ∀ z ∈ closedBall o ρ, planeLift z + s • Diamond.time ∈ Schur.opposite e b) :
    ∃ g : ℝ, 0 < g ∧ ∀ z ∈ closedBall o ρ,
      heightAt (normal e) b + |s - b 0| + 2*g + g < height (normal e) z := by
  have hc : Continuous (height (normal e)) := by unfold height; fun_prop
  obtain ⟨w,hw,hmin⟩ := (isCompact_closedBall o ρ).exists_isMinOn
    ⟨o,mem_closedBall_self hρ.le⟩ hc.continuousOn
  have h₁ := opposite_height (hd w hw)
  have ht : (planeLift w + s • Diamond.time) 0 = s := by simp [planeLift]
  have hh : heightAt (normal e) (planeLift w + s • Diamond.time) = height (normal e) w := by
    simp [heightAt, planeLift, Diamond.time]
  rw [ht,hh] at h₁
  let g := (height (normal e) w - (heightAt (normal e) b + |s - b 0|))/4
  refine ⟨g, by unfold g; linarith only [h₁], fun z hz => ?_⟩
  refine lt_of_lt_of_le ?_ (hmin hz)
  unfold g
  linarith only [h₁]

/-- The two offsets L and P are fixed on the entire compact spacetime
set. The two intermediate separating planes may depend on the time. -/
theorem separation {S : Set (Point 2)} (hc : IsCompact S) (hk : S ⊆ Schur.region e b)
    (hρ : 0 < ρ)
    (hd : ∀ z ∈ closedBall o ρ, planeLift z + s • Diamond.time ∈ Schur.opposite e b) :
    ∃ g L P : ℝ, 0 < g ∧ (∀ z ∈ closedBall o ρ, P < height (normal e) z) ∧
      ∀ (t : ℝ) (y : Place), join t y ∈ S → ∃ α β : ℝ,
        height (normal e) (planar y) < α ∧ -(α-g) ≤ L ∧ β+g = P ∧ |t-s| + g < β-α := by
  obtain ⟨g,hg,h₁⟩ := disk_margin hρ hd
  obtain ⟨T,hT⟩ := hc.exists_bound_of_continuousOn
    (((continuous_apply 0).sub (continuous_const (y := b 0))).continuousOn)
  let c := heightAt (normal e) b
  let β := c + |s-b 0| + 2*g
  refine ⟨g,-(c-T-g),β+g,hg,h₁,?_⟩
  intro t y hy
  have h₂ := region_height (hk hy)
  have h₃ := hT _ hy
  rw [section_height, Diamond.Domain.Magnetic.Plane.join_zero] at h₂
  change ‖join t y 0 - b 0‖ ≤ T at h₃
  rw [Diamond.Domain.Magnetic.Plane.join_zero, Real.norm_eq_abs] at h₃
  refine ⟨c-|t-b 0|,β,by unfold c; linarith only [h₂],by linarith only [h₃],rfl,?_⟩
  have h₄ := abs_sub_le t (b 0) s
  rw [abs_sub_comm (b 0) s] at h₄
  unfold β
  linarith only [hg,h₄]

end StressTensor.IsingIII.RealTime.Transverse
end
