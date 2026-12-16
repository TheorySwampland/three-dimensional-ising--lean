module

public import UniqueCFT.Conformal.Modular.Bisognano.Kernel
public import UniqueCFT.Analysis.Modular.Borchers.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The imaginary boost of a wedge-ordered support

Each successive displacement has positive null coordinates in the
right wedge. After complex boosting these coordinates are the two
positive null coordinates of its imaginary part, up to a common
sine factor. The spectral support therefore gives exponential damping.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open Complex MeasureTheory OSReconstruction GNS QFTInfra.Foundation
open scoped Real

variable {n : ℕ}

/-- Imaginary boost direction before multiplication by the sine. -/
def normal (s : ℝ) (x : Point 2) : Point 2 :=
  ![Real.sinh s * x 0 + Real.cosh s * x 1,
    Real.cosh s * x 0 + Real.sinh s * x 1, 0]

theorem normal_sub (s : ℝ) (x y : Point 2) :
    normal s (x-y) = normal s x - normal s y := by
  funext j
  fin_cases j <;> simp [normal] <;> ring

theorem normal_forward (s : ℝ) {x : Point 2} (hx : rightWedge x) :
    InOpenForwardCone 2 (normal s x) := by
  have hu := abs_lt.mp hx
  have hp : 0 < normal s x 0 + normal s x 1 := by
    have h := mul_pos (Real.exp_pos s) (show 0 < x 0 + x 1 by linarith only [hu.1])
    rw [← Real.cosh_add_sinh] at h
    simp [normal]
    linarith only [h]
  have hm : 0 < normal s x 0 - normal s x 1 := by
    have h := mul_pos (Real.exp_pos (-s)) (sub_pos.mpr hu.2)
    rw [← Real.cosh_sub_sinh] at h
    simp [normal]
    linarith only [h]
  refine ⟨by linarith only [hp,hm], ?_⟩
  rw [MinkowskiSpace.minkowskiNormSq_decomp]
  simp only [MinkowskiSpace.spatialNormSq, Fin.sum_univ_two]
  change -(normal s x 0)^2 + ((normal s x 1)^2 + (0 : ℝ)^2) < 0
  nlinarith only [mul_pos hp hm]

def patch (u : WedgeWord n) : Set (Config 2 n) :=
  Set.pi Set.univ (fun i => tsupport (u.f i : Point 2 → ℝ))

theorem patch_compact (u : WedgeWord n) : IsCompact (patch u) :=
  isCompact_univ_pi fun i => (u.compact i).isCompact

theorem normal_patch (u : WedgeWord n) {x : Config 2 n} (hx : x ∈ patch u) (s : ℝ) :
    (fun i => normal s (x i)) ∈ ForwardConeAbs 2 n := by
  intro i
  have he (i : Fin n) : x i ∈ tsupport (u.f i : Point 2 → ℝ) := hx i (Set.mem_univ _)
  dsimp only
  split
  · simpa only [Pi.zero_apply, sub_zero] using normal_forward s (u.first i _ (he i))
  · rename_i hi
    let j : Fin n := ⟨i.val - 1, by omega⟩
    have hji : j < i := by change i.val - 1 < i.val; omega
    have h := normal_forward s (u.separated j i hji _ (he j) _ (he i))
    rw [normal_sub] at h
    exact h

theorem rotated_im (z : ℂ) (x : Point 2) (j : Fin 3) :
    (rotated z x j).im = Real.sin z.im * normal z.re x j := by
  have hc : (cosh z).im = Real.sinh z.re * Real.sin z.im := by
    rw [Complex.cosh, show (2 : ℂ) = ((2:ℝ) : ℂ) by norm_num, div_ofReal_im, add_im,
      exp_im, exp_im, neg_re, neg_im, Real.sin_neg, Real.sinh_eq]
    ring
  have hs : (sinh z).im = Real.cosh z.re * Real.sin z.im := by
    rw [Complex.sinh, show (2 : ℂ) = ((2:ℝ) : ℂ) by norm_num, div_ofReal_im, sub_im,
      exp_im, exp_im, neg_re, neg_im, Real.sin_neg, Real.cosh_eq]
    ring
  fin_cases j <;> simp [rotated, normal, hc, hs] <;> ring

theorem exponent_real (z : ℂ) (p x : Config 2 n) :
    (exponent z p x).re =
      -(Real.sin z.im * ∑ i, ∑ j, normal z.re (x i) j * p i j) := by
  rw [exponent, I_mul_re]
  simp only [im_sum, mul_im, ofReal_re, ofReal_im, zero_mul,
    add_zero, rotated_im, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The joint spectral support region written in the original point coordinates. -/
def spectral (n : ℕ) :=
  DualConeFlat ((flattenCLEquivReal n (2+1)) '' ForwardConeAbs 2 n)

theorem spectral_nonempty (n : ℕ) : (spectral n).Nonempty :=
  ⟨0, fun _ _ => by simp⟩

theorem spectral_exponent (u : WedgeWord n) {x : Config 2 n} (hx : x ∈ patch u)
    {z : ℂ} (hz : z ∈ Borchers.strip) {p} (hp : p ∈ spectral n) :
    (exponent z (flatPoint p) x).re ≤ 0 := by
  have h := hp _ ⟨_, normal_patch u hx z.re, rfl⟩
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type] at h
  simp only [flattenCLEquivReal_apply, Equiv.symm_apply_apply] at h
  rw [exponent_real]
  exact neg_nonpos.mpr (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2) h)

end UniqueCFT.Modular.Bisognano
end
