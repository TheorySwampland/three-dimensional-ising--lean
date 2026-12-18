module

public import StressTensor.Affine.Grid
public import UniqueCFT.Lattice.Even.Floor
import Mathlib.Tactic.Positivity

/-!
The physical realization of a finite observation uses the normalized
indicators of the ordinary floor cells of side 1/s.  All grids live in
the same Lebesgue L² space.  The exceptional index zero uses unit cells.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Sampling
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open scoped RealInnerProductSpace

abbrev Physical := Lp ℝ 2 (volume : Measure (Point 2))

def width (s : ℕ) : ℝ := (max s 1 : ℕ)

theorem width_pos (s : ℕ) : 0 < width s := by unfold width; positivity

theorem width_eq (s : ℕ) (hs : 0 < s) : width s = s := by
  rw [width,max_eq_left hs]

def grid (s : ℕ) : UniqueCFT.Sampling.Grid (width s)⁻¹ :=
  floorGrid (inv_pos.mpr (width_pos s))

theorem grid_eq (s : ℕ) (hs : 0 < s) : (grid s).site = translationSite (s:ℝ)⁻¹ := by
  change translationSite (width s)⁻¹ = _
  rw [width_eq s hs]

variable (s L : ℕ)

abbrev Box (s L : ℕ) := Affine.domain s (L : ℝ)

def entry (v : Affine.Space (Box s L)) (i : Site) : ℝ :=
  if h : i ∈ Box s L then Real.sqrt (width s ^ 3) * v ⟨i,h⟩ else 0

def spatial (v : Affine.Space (Box s L)) (x : Point 2) : ℝ :=
  entry s L v ((grid s).site x)

theorem spatial_measurable (v : Affine.Space (Box s L)) : Measurable (spatial s L v) :=
  (measurable_of_countable (entry s L v)).comp (grid s).measurable

theorem spatial_norm_sq (v : Affine.Space (Box s L)) :
    (∫ x, spatial s L v x ^ 2) = ‖v‖ ^ 2 := by
  have hs := width_pos s
  have he := integral_floorGrid (inv_pos.mpr hs) (fun i => entry s L v i ^ 2) (Box s L)
    (fun i hi => by simp [entry,hi])
  refine he.trans ?_
  rw [← Finset.sum_attach,EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry,dite_eq_left i.property,mul_pow,Real.sq_sqrt (pow_nonneg hs.le _),
    inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hs.ne')]

theorem spatial_memLp (v : Affine.Space (Box s L)) :
    MemLp (spatial s L v) 2 volume := by
  by_cases hv : v = 0
  · subst v
    have he : spatial s L 0 = 0 := by
      funext x
      simp [spatial,entry]
    rw [he]
    exact MemLp.zero
  apply (memLp_two_iff_integrable_sq (spatial_measurable s L v).aestronglyMeasurable).mpr
  by_contra h
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
    ((spatial_norm_sq s L v).symm.trans (integral_undef h))

def siteLift : Affine.Space (Box s L) →ₗᵢ[ℝ] Physical where
  toFun v := (spatial_memLp s L v).toLp _
  map_add' v w := by
    apply Lp.ext
    filter_upwards [(spatial_memLp s L (v+w)).coeFn_toLp,
      Lp.coeFn_add ((spatial_memLp s L v).toLp _) ((spatial_memLp s L w).toLp _),
      (spatial_memLp s L v).coeFn_toLp,(spatial_memLp s L w).coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂,Pi.add_apply,h₃,h₄]
    by_cases h : (grid s).site x ∈ Box s L
    · simp [spatial,entry,h,PiLp.add_apply,mul_add]
    simp [spatial,entry,h]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(spatial_memLp s L (c • v)).coeFn_toLp,
      Lp.coeFn_smul c ((spatial_memLp s L v).toLp _),
      (spatial_memLp s L v).coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁,RingHom.id_apply,h₂,Pi.smul_apply,h₃]
    by_cases h : (grid s).site x ∈ Box s L
    · simp [spatial,entry,h,PiLp.smul_apply,mul_left_comm]
    simp [spatial,entry,h]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← spatial_norm_sq s L v]
    apply integral_congr_ae
    filter_upwards [(spatial_memLp s L v).coeFn_toLp] with x h
    rw [Real.inner_apply,sq]
    exact congrArg₂ (· * ·) h h

theorem siteLift_spatial (v : Affine.Space (Box s L)) :
    siteLift s L v =ᵐ[volume] spatial s L v := (spatial_memLp s L v).coeFn_toLp

theorem siteLift_ae (hs : 0 < s) (v : Affine.Space (Box s L)) :
    siteLift s L v =ᵐ[volume] fun x =>
      if h : (grid s).site x ∈ Affine.domain s (L:ℝ) then
        Real.sqrt ((s:ℝ)^3) * v ⟨_,h⟩ else 0 := by
  refine (siteLift_spatial s L v).trans (Eventually.of_forall fun x => ?_)
  rw [spatial,entry,show width s ^ 3 = (s:ℝ)^3 by rw [width_eq s hs]]

end StressTensor.Local.Grid
