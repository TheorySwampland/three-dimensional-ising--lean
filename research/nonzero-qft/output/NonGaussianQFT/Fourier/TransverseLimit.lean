module

public import NonGaussianQFT.Fourier.AROne
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A square root of transverse damping

The overlap of translates of a normalized one-sided geometric weight on
the plane gives exactly the exponential damping at their displacement.
The double sum can thus be approximated using the same finite set in both
variables, as required for reflection positivity.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier.Transverse

open Filter
open scoped Topology

abbrev Plane := ℤ × ℤ

/-- A product of one-sided geometric weights, normalized in the square norm. -/
def weight (ρ : ℝ) (x : Plane) : ℝ :=
  (1 - ρ^2) * (oneSide ρ x.1 * oneSide ρ x.2)

private theorem oneSide_nonneg {ρ : ℝ} (hp : 0 ≤ ρ) : 0 ≤ oneSide ρ := by
  intro j
  change 0 ≤ if 0 ≤ j then ρ ^ j.natAbs else 0
  split
  · exact pow_nonneg hp _
  · exact le_rfl

private theorem summable_weight {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1) : Summable (weight ρ) := by
  have h := summable_oneSide hp hl
  exact (h.mul_of_nonneg h (oneSide_nonneg hp) (oneSide_nonneg hp)).mul_left _

/-- Taking the overlap coordinate by coordinate accounts for both factors
of the normalization. -/
private theorem overlap {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1) (z : Plane) :
    (∑' x : Plane, weight ρ (x - z) * weight ρ x) = ρ^(z.1.natAbs + z.2.natAbs) := by
  have h (t : ℤ) : 0 ≤ fun j => oneSide ρ j * oneSide ρ (j - t) :=
    fun _ => mul_nonneg (oneSide_nonneg hp _) (oneSide_nonneg hp _)
  have h₁ := hasSum_oneSide_mul hp hl z.1
  have h₂ := hasSum_oneSide_mul hp hl z.2
  have hs := (h₁.mul h₂ (h₁.summable.mul_of_nonneg h₂.summable (h _) (h _))).mul_left
    ((1 - ρ^2)^2)
  have hρ : 0 < 1 - ρ^2 := sub_pos.mpr (pow_lt_one₀ hp hl (by decide))
  refine (hs.congr_fun (g := fun x : Plane => weight ρ (x - z) * weight ρ x) ?_).tsum_eq.trans ?_
  · intro x
    simp only [weight, Prod.fst_sub, Prod.snd_sub]
    ring
  · rw [pow_add]
    field_simp

/-- From displacement and terminal point recover the two points. -/
private def pairEquiv : Plane × Plane ≃ Plane × Plane where
  toFun p := (p.2 - p.1, p.2)
  invFun p := (p.2 - p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem tendsto_square :
    Tendsto (fun S : Finset Plane => S ×ˢ S) atTop atTop := by
  refine tendsto_atTop.mpr fun T => ?_
  filter_upwards [eventually_ge_atTop (T.image Prod.fst ∪ T.image Prod.snd)] with S hS
  exact fun _ hx => Finset.mem_product.mpr
    ⟨hS (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)),
      hS (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩

/-- Pass from finite quadratic forms to the damped sum of a bounded kernel
of the displacement. -/
theorem tendsto_weighted_sum {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1)
    (F : Plane → ℝ) (hF : ∀ z, |F z| ≤ 1) :
    Tendsto (fun S : Finset Plane => ∑ x ∈ S, ∑ y ∈ S,
      weight ρ x * weight ρ y * F (y - x)) atTop
      (𝓝 (∑' z : Plane, ρ^(z.1.natAbs + z.2.natAbs) * F z)) := by
  let G (p : Plane × Plane) := weight ρ p.1 * weight ρ p.2 * F (p.2 - p.1)
  have hw := (summable_weight hp hl).abs
  have hs : Summable G := by
    refine (hw.mul_of_nonneg hw (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).of_norm_bounded ?_
    intro p
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hF _)
  have he : (∑' p, G p) = ∑' z : Plane, ρ^(z.1.natAbs + z.2.natAbs) * F z := by
    rw [← pairEquiv.tsum_eq G]
    refine (pairEquiv.summable_iff.mpr hs).tsum_prod.trans (tsum_congr fun z => ?_)
    simp only [Function.comp_apply, pairEquiv, Equiv.coe_fn_mk, G, sub_sub_cancel, tsum_mul_right,
      overlap hp hl]
  rw [← he]
  have ht : Tendsto (fun S : Finset (Plane × Plane) => ∑ p ∈ S, G p) atTop
      (𝓝 (∑' p, G p)) := hs.hasSum
  simpa only [Function.comp_def, Finset.sum_product, G] using ht.comp tendsto_square

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier.Transverse
end
