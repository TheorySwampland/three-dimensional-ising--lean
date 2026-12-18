module

public import StressTensor.Local.Support.Shell
public import StressTensor.Local.Adjoint
public import StressTensor.Local.Grid.Mask
import Mathlib.Tactic.Linarith

/-! Only the discarded boundary strip contributes to the projected error.
The finite grid may extend past the nominal cube by one mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Support

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology RealInnerProductSpace

variable {M s : ℕ} {δ : ℝ} {ψ φ : RealTest}

theorem projected_error (hs : 0 < s) (hδ : (s:ℝ)⁻¹ ≤ δ)
    (h₁ : ∀ x, ‖x‖ ≤ (M:ℝ)-δ → φ x = ψ x)
    (h₂ : ∀ x, |ψ x-φ x| ≤ |ψ x|) :
    dist (project (Grid.siteLift s M) (ψ.toLp 2 volume))
      (project (Grid.siteLift s M) (φ.toLp 2 volume)) ^ 2 ≤
      ∫ x, (shell M δ).indicator (fun y => (ψ y)^2) x := by
  let S := shell M δ
  let f : Point 2 → ℝ := fun x => ψ x - φ x
  have hm : MemLp (S.indicator f) 2 volume :=
    ((ψ.memLp 2 volume).sub (φ.memLp 2 volume)).indicator (shell_measurable M δ).nullMeasurableSet
  let e : Grid.Physical := hm.toLp _
  have he : e =ᵐ[volume] S.indicator f := hm.coeFn_toLp
  have hp : project (Grid.siteLift s M) (ψ.toLp 2 volume - φ.toLp 2 volume) =
      project (Grid.siteLift s M) e := by
    apply ext_inner_right ℝ
    intro z
    rw [project_inner, project_inner, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [he, Lp.coeFn_sub (ψ.toLp 2 volume) (φ.toLp 2 volume),
      ψ.coeFn_toLp 2 volume, φ.coeFn_toLp 2 volume, Grid.siteLift_ae s M hs z]
      with x he' hsub hψ hφ hz
    rw [hsub, Pi.sub_apply, hψ, hφ, he', hz, Real.inner_apply, Real.inner_apply]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
    rw [Set.indicator_of_notMem hx, zero_mul]
    split
    · next hi =>
      have hm' := (Grid.mem_box hs M _).mp hi
      rw [Grid.mesh_eq _ hs] at hm'
      have ht := Fourier.near hs x
      rw [norm_sub_rev] at ht
      have hu := norm_le_norm_sub_add x (latticePoint (s:ℝ)⁻¹ ((Grid.grid s).site x))
      have hx' : ‖x‖ ≤ (M:ℝ) - δ := by
        by_contra h
        apply hx
        change |‖x‖ - (M:ℝ)| ≤ δ
        rw [abs_le]
        constructor
        · linarith only [h]
        · linarith only [hδ, hm', ht, hu]
      rw [h₁ _ hx', sub_self, zero_mul]
    · exact mul_zero _
  rw [dist_eq_norm, ← map_sub, hp]
  refine (pow_le_pow_left₀ (norm_nonneg _) (project_norm _ e) 2).trans ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_mono_ae (L2.integrable_inner e e) (shell_integrable ψ M δ) ?_
  filter_upwards [he] with x hx
  rw [hx, Real.inner_apply]
  change S.indicator f x * S.indicator f x ≤ S.indicator (fun y => (ψ y)^2) x
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ← sq]
    exact sq_le_sq.mpr (h₂ x)
  rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]

end StressTensor.Local.Support
end
