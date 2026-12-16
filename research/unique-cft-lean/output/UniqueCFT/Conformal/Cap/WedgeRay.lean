module

public import UniqueCFT.Geometry.Sector.Wedge
public import UniqueCFT.Conformal.Diamond.NullFrame
public import UniqueCFT.Conformal.Spectrum.Physical
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! The future null displacement that increments the second wedge
coordinate by one. Its partner at the antipodal angle completes the
unit time displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open UniqueCFT.Geometry Geometry.Sector Diamond GNS.Spectrum QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open scoped Real

def ray (θ : ℝ) : Point 2 := ![(1:ℝ)/2,Real.cos θ/2,Real.sin θ/2]

theorem ray_future (θ : ℝ) : ray θ ∈ closedFutureCone 2 := by
  simp only [closedFutureCone,Set.mem_ofPred_eq,square_eq,Fin.sum_univ_two]
  change 0 ≤ (1:ℝ)/2 ∧ -((1:ℝ)/2)^2 + ((Real.cos θ/2)^2 + (Real.sin θ/2)^2) ≤ 0
  refine ⟨by norm_num,le_of_eq ?_⟩
  linear_combination (1/4)*Real.sin_sq_add_cos_sq θ

theorem ray_add (θ : ℝ) : ray θ + ray (θ+π) = time := by
  funext i
  fin_cases i <;> simp [time,ray,Real.cos_add_pi,Real.sin_add_pi] <;> ring

theorem projection_frame (θ : ℝ) (x : Point 2) :
    projection θ (nullFrame x) = x 0 - Real.cos θ * x 1 - Real.sin θ * x 2 :=
  projection_ofSpaceTime _ _ _ _

theorem projection_time (θ t : ℝ) : projection θ (nullFrame (t • time)) = t := by
  simp [projection_frame,time]

theorem projection_ray (θ t : ℝ) : projection θ (nullFrame (t • ray θ)) = 0 := by
  simp [projection_frame,ray]
  linear_combination -(t/2)*Real.sin_sq_add_cos_sq θ

theorem projection_ray_pi (θ t : ℝ) :
    projection (θ+π) (nullFrame (t • ray θ)) = t := by
  rw [projection_add_pi,projection_ray]
  change t*(Real.cos θ/2) + t*(1/2:ℝ) - (t*(Real.cos θ/2) - t*(1/2:ℝ)) - 0 = t
  ring

theorem wedge_shift (s b θ : ℝ) (x : Point 2) :
    Wedge.shifted (-nullFrame x) (wedge s b θ) =
      wedge (s + projection θ (nullFrame x)) (b + projection (θ+π) (nullFrame x)) θ := by
  ext p
  have h (φ : ℝ) : projection φ (p + -nullFrame x) =
      projection φ p - projection φ (nullFrame x) := by
    simp only [projection,Geometry.RayCut.depth,Prod.fst_add,Prod.snd_add,
      Prod.fst_neg,Prod.snd_neg]
    ring
  simp only [Wedge.shifted,wedge,Set.mem_ofPred_eq,h,sub_lt_iff_lt_add,lt_sub_iff_add_lt]

theorem wedge_shift_ray (s b θ t : ℝ) :
    Wedge.shifted (-nullFrame (t • ray θ)) (wedge s b θ) = wedge s (b+t) θ := by
  rw [wedge_shift,projection_ray,projection_ray_pi,add_zero]

theorem wedge_shift_time (s b θ t : ℝ) :
    Wedge.shifted (-nullFrame (t • time)) (wedge s b θ) = wedge (s+t) (b+t) θ := by
  rw [wedge_shift,projection_time,projection_time]

theorem wedge_periodic (s b : ℝ) : Function.Periodic (wedge s b) (2*π) := by
  intro θ
  ext p
  simp only [wedge,Set.mem_ofPred_eq,projection,Real.cos_add_pi,Real.sin_add_pi,Real.cos_add_two_pi,
    Real.sin_add_two_pi]

theorem wedge_open (s b θ : ℝ) : IsOpen (wedge s b θ) := by
  have hc (φ : ℝ) : Continuous (projection φ) := by
    unfold projection Geometry.RayCut.depth
    fun_prop
  exact (isOpen_lt (hc θ) continuous_const).inter (isOpen_lt continuous_const (hc (θ+π)))

theorem wedge_graph_open (s b : ℝ) :
    IsOpen {z : ℝ × Wedge.Point | z.2 ∈ wedge s b z.1} := by
  have hc (c : ℝ) : Continuous (fun z : ℝ × Wedge.Point => projection (z.1+c) z.2) := by
    unfold projection Geometry.RayCut.depth
    fun_prop
  have h := hc 0
  simp only [add_zero] at h
  exact (isOpen_lt h continuous_const).inter (isOpen_lt continuous_const (hc π))

end UniqueCFT.Cap
end
