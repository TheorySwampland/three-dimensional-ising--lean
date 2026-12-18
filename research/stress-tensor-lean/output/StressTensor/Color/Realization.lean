module

public import StressTensor.Color.Integral
public import StressTensor.Color.Volume
public import StressTensor.Color.Exclusion
import StressTensor.Detect.Fold

/-! The annular representation uses the same kernel on every scale.
Only the deterministic factor of the inner state depends on radial time. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial StressTensor.Cone StressTensor.Separation
open StressTensor.Shear
open Real (exp exp_pos)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ t : ℝ} {n : ℕ} {f : Fin n → RealTest} {x y u : Space μ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}

theorem reflected_branch (E : MatrixElement) (f : Fin n → RealTest) (σ : Fin n → Fin 4)
    (hi : Integrable (fun z : Config 2 n =>
        (∏ i, image (σ i) (f i) (z i)) * E (List.ofFn z))) :
    Integrable (branch E f σ) ∧
    (∫ z : Config 2 n, (∏ i, image (σ i) (f i) (z i)) * E (List.ofFn z)) =
      ∫ z, branch E f σ z := by
  unfold branch
  simpa only [image_apply, act_twice] using reflected_integral σ hi

theorem scale_branch (E : MatrixElement) (c : ℝ) (f : Fin n → RealTest) (σ : Fin n → Fin 4) :
    branch (fun l => c * E l) f σ = fun z => c * branch E f σ z := by
  funext z
  exact mul_left_comm _ _ _

theorem represents_matrix (hx : Lowest hμ hcf x) (hy : Lowest hμ hcf y)
    (hu : Mode hcf.1 Δ u) (hb : Reads (Element.point hμ hcf.1 u)) (ht : 0 ≤ t) :
    Represents hcf.1 t x y (fun l => exp (-3*t) * Element.matrix hμ hcf.1 x y u l) 1 := by
  intro n f hf hΩ _ σ hd
  have hΩ' (i) : tsupport ⇑(image (σ i) (f i)) ⊆ outside (exp (-t)) ∩ inside 1 := by
    intro z hz
    have hh := hΩ i (image_tsupport (σ i) (f i) hz)
    change act (σ i) z ∈ outside (exp (-t)) ∩ inside 1 at hh
    simpa only [Set.mem_inter_iff, outside, inside, Set.mem_ofPred_eq, act_radius] using hh
  obtain ⟨hi, he⟩ := sandwich_integral hμ hcf hx.2 hy.2 hu hb ht
    (fun i => image_compact (σ i) (hf i).compact) hΩ' hd
  obtain ⟨hj, he'⟩ := reflected_branch (Element.matrix hμ hcf.1 x y u) f σ hi
  obtain ⟨hk, he''⟩ := confine_branch _ σ (fun i => (hΩ i).trans Set.inter_subset_right) hj
  rw [scale_branch]
  exact ⟨hk.const_mul _, by rw [integral_const_mul, he, he', he'']⟩

theorem matrix_scale (E : MatrixElement) (c : ℝ) (p : Pairing) :
    matrix (fun l => c * E l) p = c * matrix E p := by
  induction p generalizing E with
  | nil => rfl
  | cons v p ih =>
    obtain ⟨i, x, y⟩ := v
    have hC : C (fun l => c * E l) i x y = fun l => c * C E i x y l := by
      funext l
      rw [C, C, Finset.mul_sum]
    rw [matrix_cons, matrix_cons, hC, ih]

theorem zero_of_matrix (hx : Lowest hμ hcf x) (hy : Lowest hμ hcf y)
    (hu : Mode hcf.1 Δ u) (hb : Reads (Element.point hμ hcf.1 u))
    (h : separated (Element.matrix hμ hcf.1 x y u)) :
    x = 0 ∨ y = 0 := by
  apply zero_or_zero hx hy
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine ⟨_, 1, represents_matrix hx hy hu hb ht, ?_, ?_⟩
  · intro l m hp
    exact congrArg (exp (-3*t) * ·) (Element.symmetric hμ hcf.1 x y u hp)
  intro p hp
  rw [matrix_scale, h p hp, mul_zero]

end StressTensor.Color
end
