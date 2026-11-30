module

public import NonzeroQFT.SpectralPacketNative
public import NonzeroQFT.SpectralYukawaInversion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Multiplication by the delayed Yukawa kernel preserves reflected packet positivity. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory NonzeroQFT

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def shellPhase (q y : Plane) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ q y : ℂ))

private theorem shellPhase_sub (q x y : Plane) :
    star (shellPhase q x) * shellPhase q y = shellPhase q (y - x) := by
  rw [shellPhase, shellPhase, shellPhase, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal, inner_sub_right, Complex.ofReal_sub]
  ring

private theorem shellWeight_add (m A s t : ℝ) (q : Plane) :
    yukawaShellWeight m (A + (s + t)) q =
      Real.exp (-s * yukawaEnergy m q) * Real.exp (-t * yukawaEnergy m q) *
        yukawaShellWeight m A q := by
  unfold yukawaShellWeight
  rw [← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private theorem integrable_shellTerm {m A : ℝ} (hA : 0 < A) (y : Plane) :
    Integrable (fun q => shellPhase q y * (yukawaShellWeight m A q : ℂ)) := by
  have hphase : Continuous (fun q : Plane => shellPhase q y) := by
    unfold shellPhase
    fun_prop
  apply ((Complex.ofRealCLM.integrable_comp (integrable_yukawaShellWeight m hA))).bdd_mul
    (c := 1) hphase.aestronglyMeasurable
  exact ae_of_all _ fun q => (Complex.norm_exp_I_mul_ofReal (inner ℝ q y)).le

/-- The inverse mass-shell representation writes each Yukawa-weighted Gram form
as an integral of Gram forms of the original kernel with modified coefficients. -/
theorem HasSpatialPacketPositivity.yukawa {G : Type*}
    {K : ℝ → EuclideanSpace ℝ (Fin 2) → G → G → ℂ} (h : HasSpatialPacketPositivity K)
    {m A : ℝ} (hm : 0 < m) (hA : 0 < A) :
    HasSpatialPacketPositivity (fun t y g k => yukawaSlice m (A + t) y • K t y g k) := by
  intro ι _ d s hs y g
  let F (r u : ι) (q : Plane) := star (d r) * d u *
    ((shellPhase q (y u - y r) * (yukawaShellWeight m (A + (s r + s u)) q : ℂ)) *
      K (s r + s u) (y u - y r) (g r) (g u))
  have htime (r u : ι) : 0 < A + (s r + s u) :=
    add_pos_of_pos_of_nonneg hA (add_nonneg (hs r) (hs u))
  have hF (r u : ι) : Integrable (F r u) :=
    ((integrable_shellTerm (htime r u) (y u - y r)).mul_const _).const_mul _
  have hrow (r : ι) : Integrable (fun q => ∑ u, F r u q) :=
    integrable_finsetSum _ fun u _ => hF r u
  have hsum : Integrable (fun q => ∑ r, ∑ u, F r u q) :=
    integrable_finsetSum _ fun r _ => hrow r
  have hEq : (∫ q, ∑ r, ∑ u, F r u q) =
      ∑ r, ∑ u, star (d r) * d u *
        (yukawaSlice m (A + (s r + s u)) (y u - y r) •
          K (s r + s u) (y u - y r) (g r) (g u)) := by
    rw [integral_finsetSum _ (fun r _ => hrow r)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ (fun u _ => hF r u)]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [F, integral_const_mul, integral_mul_const, Complex.real_smul]
    rw [yukawaSlice_eq_integral_yukawaShellWeight hm (htime r u)]
    rfl
  have hp (q : Plane) : (∑ r, ∑ u, F r u q).im = 0 ∧ 0 ≤ (∑ r, ∑ u, F r u q).re := by
    let v (r : ι) : ℂ := d r *
      ((Real.exp (-s r * yukawaEnergy m q) : ℝ) : ℂ) * shellPhase q (y r)
    have hv := h ι v s hs y g
    dsimp only at hv
    have hsplit : (∑ r, ∑ u, F r u q) = yukawaShellWeight m A q •
        ∑ r, ∑ u, star (v r) * v u * K (s r + s u) (y u - y r) (g r) (g u) := by
      simp only [Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => ?_
      have hre : star ((Real.exp (-s r * yukawaEnergy m q) : ℝ) : ℂ) =
          ((Real.exp (-s r * yukawaEnergy m q) : ℝ) : ℂ) := Complex.conj_ofReal _
      simp only [F, v, shellWeight_add, Complex.ofReal_mul, ← shellPhase_sub, star_mul, hre]
      ring
    rw [hsplit, Complex.smul_im, Complex.smul_re, hv.1, smul_zero, smul_eq_mul]
    exact ⟨rfl, mul_nonneg (yukawaShellWeight_pos hm A q).le hv.2⟩
  dsimp only
  rw [← hEq, ← Complex.imCLM_apply, ← Complex.reCLM_apply,
    ← Complex.imCLM.integral_comp_comm hsum, ← Complex.reCLM.integral_comp_comm hsum]
  constructor
  · simpa only [Complex.imCLM_apply, integral_zero] using
      (integral_congr_ae (ae_of_all _ fun q => (hp q).1))
  · exact integral_nonneg fun q => (hp q).2

end ConstructiveQFT.Model.Ising3D.ScalingLimit
