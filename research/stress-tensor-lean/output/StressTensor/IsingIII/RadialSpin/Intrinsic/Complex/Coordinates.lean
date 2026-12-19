module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Complex.Basic
public import UniqueCFT.Conformal.Radial.Level

/-! Complex pairings against real sphere vectors separate the two real
components. Real radial operators act on these components separately. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace

variable {μ : FieldLaw} {Δ : ℝ}

theorem embed_pair (v : Space μ) (x : Sphere μ) :
    ⟪embed v, x⟫_ℂ = (⟪v, re x⟫_ℝ : ℂ) + Complex.I * (⟪v, im x⟫_ℝ : ℂ) := by
  calc
    _ = ⟪embed v, embed (re x) + Complex.I • embed (im x)⟫_ℂ := by rw [parts]
    _ = _ := by rw [inner_add_right, inner_smul_right (embed v) (embed (im x)) Complex.I,
      embed_inner, embed_inner]

theorem embed_pair_re (v : Space μ) (x : Sphere μ) :
    (⟪embed v, x⟫_ℂ).re = ⟪v, re x⟫_ℝ := by rw [embed_pair]; simp

theorem embed_pair_im (v : Space μ) (x : Sphere μ) :
    (⟪embed v, x⟫_ℂ).im = ⟪v, im x⟫_ℝ := by rw [embed_pair]; simp

@[simp] theorem re_embed (v : Space μ) : re (embed v) = v := by
  apply ext_inner_left ℝ
  intro w
  rw [← embed_pair_re, embed_inner, Complex.ofReal_re]

@[simp] theorem im_embed (v : Space μ) : im (embed v) = 0 := by
  apply ext_inner_left ℝ
  intro w
  rw [← embed_pair_im, embed_inner, Complex.ofReal_im, inner_zero_right]

theorem re_I (x : Sphere μ) : re (Complex.I • x) = -im x := by
  apply ext_inner_left ℝ
  intro v
  rw [← embed_pair_re, inner_smul_right (embed v) x Complex.I, Complex.I_mul_re, embed_pair_im, inner_neg_right]

theorem im_I (x : Sphere μ) : im (Complex.I • x) = re x := by
  apply ext_inner_left ℝ
  intro v
  rw [← embed_pair_im, inner_smul_right (embed v) x Complex.I, Complex.I_mul_im, embed_pair_re]

theorem sphere_ext {x y : Sphere μ} (hr : re x = re y) (hi : im x = im y) : x = y := by
  calc
    x = embed (re x) + Complex.I • embed (im x) := (parts x).symm
    _ = y := by rw [hr, hi, parts]

/-- A real detection family determines complex vectors as well. -/
theorem detect {ι : Type*} (V : ι → Space μ)
    (hV : ∀ x : Space μ, (∀ i, ⟪V i, x⟫_ℝ = 0) → x = 0)
    {x y : Sphere μ} (he : ∀ i, ⟪embed (V i), x⟫_ℂ = ⟪embed (V i), y⟫_ℂ) : x = y := by
  apply sphere_ext
  · apply sub_eq_zero.mp
    apply hV
    intro i
    rw [inner_sub_right, ← embed_pair_re, ← embed_pair_re, he, sub_self]
  apply sub_eq_zero.mp
  apply hV
  intro i
  rw [inner_sub_right, ← embed_pair_im, ← embed_pair_im, he, sub_self]

def extend (A : Space μ →L[ℝ] Space μ) (x : Sphere μ) : Sphere μ :=
  embed (A (re x)) + Complex.I • embed (A (im x))

@[simp] theorem re_extend (A : Space μ →L[ℝ] Space μ) (x : Sphere μ) :
    re (extend A x) = A (re x) := by simp [extend, re_I]

@[simp] theorem im_extend (A : Space μ →L[ℝ] Space μ) (x : Sphere μ) :
    im (extend A x) = A (im x) := by simp [extend, im_I]

def Energy (hs : IsScaleCovariant μ Δ) (d : ℝ) (x : Sphere μ) : Prop :=
  Mode hs d (re x) ∧ Mode hs d (im x)

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
