module

public import StressTensor.Charge.Integral
public import StressTensor.Charge.Support
import StressTensor.Charge.Shape
import StressTensor.Charge.Polar
import Mathlib.MeasureTheory.Integral.Prod

/-! Evaluate the two sides of the Ward identity after the common change
of variables. Each side is a limit over a compact set independent of t. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {Δ : ℝ} {χ : ℝ → ℝ} {f F : Point 2 → ℝ}

def response (Δ : ℝ) (f F : Point 2 → ℝ) (t : ℝ) (q : Pair) : ℝ :=
  radius (t ^ 2 • q.1 - (e + t ^ 2 • q.2)) ^ (-2 * Δ) * (F q.1 * f q.2)

def insertion (Δ c : ℝ) (χ : ℝ → ℝ) (f : Point 2 → ℝ) (t : ℝ) (p : Triple) : ℝ :=
  c * profile Δ χ t p.1 p.2.1 p.2.2 * (f p.2.1 * f p.2.2)

private theorem radius_e : radius (-e) = 1 := by
  norm_num [radius, e, Fin.sum_univ_succ]

private theorem pair_product (g h : Point 2 → ℝ) :
    (∫ q : Pair, g q.1 * h q.2) = (∫ x, g x) * ∫ y, h y :=
  integral_prod_mul g h

theorem Window.response_limit (w : Window Δ χ f F) :
    Tendsto (fun t => ∫ q, response Δ f F t q) (𝓝[>] 0) (𝓝 Δ) := by
  have hr : Continuous radius := by unfold radius; fun_prop
  have hm (t : ℝ) : AEStronglyMeasurable (response Δ f F t) volume := by
    have hc : Continuous (fun q : Pair => radius (t ^ 2 • q.1 - (e + t ^ 2 • q.2))) :=
      hr.comp (by fun_prop)
    exact ((hc.measurable.pow_const _).mul
      ((w.contF.comp continuous_fst).mul (w.cont.comp continuous_snd)).measurable).aestronglyMeasurable
  have hzero : ∀ t q, q ∉ tsupport F ×ˢ tsupport f → response Δ f F t q = 0 := by
    intro t q hq
    simp only [Set.mem_prod, not_and_or] at hq
    rcases hq with h | h <;> simp [response, image_eq_zero_of_notMem_tsupport h]
  have hC (q : Pair) (_ : q ∈ tsupport F ×ˢ tsupport f) :
      ContinuousAt (fun p : ℝ × Pair => response Δ f F p.1 p.2) (0, q) := by
    have hD : Continuous (fun p : ℝ × Pair =>
        radius (p.1 ^ 2 • p.2.1 - (e + p.1 ^ 2 • p.2.2))) := hr.comp (by fun_prop)
    exact (hD.continuousAt.rpow_const (.inl (by simp [radius_e]))).mul
      (((w.contF.comp continuous_snd.fst).mul (w.cont.comp continuous_snd.snd)).continuousAt)
  have h := (compact_integral_limit (w.compactF.isCompact.prod w.compact.isCompact)
    _ hzero hm hC).2
  have h0 : (∫ q, response Δ f F 0 q) = Δ := by
    simp only [response, zero_pow (by decide : 2 ≠ 0), zero_smul, add_zero, zero_sub, radius_e,
      Real.one_rpow, one_mul, pair_product, w.mass, w.massF, mul_one]
  rw [h0] at h
  exact h

private theorem profile_vanish {u : Point 2} (hu : shell χ u = 0)
    (Δ t : ℝ) (x y : Point 2) : profile Δ χ t u x y = 0 := by
  unfold profile
  split
  · simp [hu, contract]
  by_cases h : u = 0
  · simp [h, radius]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  change u i ≠ 0 at hi
  have hc := congrArg (fun M : Tensor => M i i) hu
  simp only [shell, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.zero_apply]
    at hc
  rw [eq_zero_of_ne_zero_of_mul_right_eq_zero (mul_ne_zero hi hi) hc, zero_div, mul_zero]

theorem Window.insertion_limit (w : Window Δ χ f F) (c : ℝ) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable (insertion Δ c χ f t) volume) ∧
    Tendsto (fun t => ∫ p, insertion Δ c χ f t p) (𝓝[>] 0) (𝓝 (c * (2 / 3) * -(4 * Real.pi))) := by
  let S := tsupport (shell χ) ×ˢ (tsupport f ×ˢ tsupport f)
  have hs : IsCompact S :=
    w.shell_compact.isCompact.prod (w.compact.isCompact.prod w.compact.isCompact)
  have hm (t : ℝ) : AEStronglyMeasurable (insertion Δ c χ f t) volume :=
    ((measurable_const.mul (profile_measurable Δ w.smooth t)).mul
      ((w.cont.comp continuous_snd.fst).mul (w.cont.comp continuous_snd.snd)).measurable).aestronglyMeasurable
  have hzero : ∀ t p, p ∉ S → insertion Δ c χ f t p = 0 := by
    intro t p h
    simp only [S, Set.mem_prod, not_and_or] at h
    rcases h with hu | hx | hy
    · simp [insertion, profile_vanish (image_eq_zero_of_notMem_tsupport hu)]
    · simp [insertion, image_eq_zero_of_notMem_tsupport hx]
    · simp [insertion, image_eq_zero_of_notMem_tsupport hy]
  have hC (p : Triple) (hp : p ∈ S) :
      ContinuousAt (fun q : ℝ × Triple => insertion Δ c χ f q.1 q.2) (0, p) :=
    (continuousAt_const.mul (profile_continuousAt Δ w.smooth p.1 p.2.1 p.2.2
      (w.shell_ne hp.1))).mul (((w.cont.comp continuous_snd.snd.fst).mul
        (w.cont.comp continuous_snd.snd.snd)).continuousAt)
  have h := compact_integral_limit hs _ hzero hm hC
  have h0 : (∫ p, insertion Δ c χ f 0 p) = c * (2 / 3) * -(4 * Real.pi) := by
    let A (u : Point 2) := c * ((2 / 3 : ℝ) * (2 * deriv χ (radius u ^ 2) / radius u))
    have hi : (∫ p, insertion Δ c χ f 0 p) =
        (∫ u, A u) * ∫ q : Pair, f q.1 * f q.2 := by
      simp only [insertion, profile, lt_self_iff_false, ite_false]
      exact integral_prod_mul A (fun q : Pair => f q.1 * f q.2)
    rw [hi, pair_product, w.mass]
    unfold A
    rw [integral_const_mul, integral_const_mul, polar w.smooth w.inner w.outer]
    ring
  exact ⟨h.1, h0 ▸ h.2⟩

end StressTensor.Charge
end
