module

public import NonzeroQFT.SpectralPacketFourierNative
public import NonzeroQFT.SpectralPacketFourierYukawaGram
public import NonzeroQFT.SpectralYukawa

/-! # Fourier localization after delayed Yukawa regularization -/

@[expose] public section
noncomputable section

open MeasureTheory Set NonzeroQFT
open scoped ComplexOrder

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The reflected Fourier matrix in (A7) at a fixed positive delay and mass. -/
def delayedYukawaFourier {G : Type*} (C : ℝ → EuclideanSpace ℝ (Fin 2) → G → G → ℂ)
    (m A : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (g h : G) : ℂ :=
  yukawaCorrelationFourier (fun u y => C u y g h) m (A + t) p

private theorem continuous_packet_yukawaSlice (m : ℝ) {t : ℝ} (ht : 0 < t) :
    Continuous (yukawaSlice m t) := by
  unfold yukawaSlice
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  intro y
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (sq_nonneg _))).ne'

/-- Every entry of the delayed Fourier matrix is continuous in time. -/
theorem continuous_delayedYukawaFourier {G : Type*} {C : ℝ → EuclideanSpace ℝ (Fin 2) → G → G → ℂ}
    {m A B : ℝ} (hm : 0 < m) (hB : ∀ t y g h, ‖C t y g h‖ ≤ B)
    (hc : ∀ g h, Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => C z.1 z.2 g h))
    (p : EuclideanSpace ℝ (Fin 2)) (g h : G) : Continuous (fun t => delayedYukawaFourier C m A p t g h) :=
  (continuous_yukawaCorrelationFourier (fun u y => C u y g h) hm (fun t y => hB t y g h)
    (hc g h)).comp ((continuous_const.add continuous_id).prodMk continuous_const)

/-- The bound (A6) at positive delay still has decay rate `m`. -/
theorem norm_delayedYukawaFourier_le {G : Type*} {C : ℝ → EuclideanSpace ℝ (Fin 2) → G → G → ℂ}
    {m A B : ℝ} (hm : 0 < m) (hA : 0 ≤ A) (hB : ∀ t y g h, ‖C t y g h‖ ≤ B)
    (p : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) (g h : G) :
    ‖delayedYukawaFourier C m A p t g h‖ ≤ B / (2 * m) * Real.exp (-m * t) := by
  have hb := (norm_nonneg (C 0 0 g h)).trans (hB 0 0 g h)
  apply (norm_yukawaCorrelationFourier_le (fun u y => C u y g h) hm (fun u y => hB u y g h) _ _).trans
  rw [abs_of_nonneg (add_nonneg hA ht)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (le_add_of_nonneg_left hA) (neg_nonpos.mpr hm.le)))
    (div_nonneg hb (by positivity))

/-- Fixed momentum Hankel positivity for the Yukawa transform of the
delayed reflected kernel. -/
theorem delayedYukawaFourier_positive {G : Type*}
    {C : ℝ → EuclideanSpace ℝ (Fin 2) → G → G → ℂ} {m A B : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hB : ∀ t y g h, ‖C t y g h‖ ≤ B)
    (hc : ∀ g h, Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => C z.1 z.2 g h))
    (hrp : HasSpatialPacketPositivity
      (fun t y g h => C (A + t) y g h))
    (p : EuclideanSpace ℝ (Fin 2)) (ι : Type) [Fintype ι] (c : ι → ℂ) (s : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i) (g : ι → G) :
    0 ≤ ∑ i, ∑ j, star (c i) * c j * delayedYukawaFourier C m A p (s i + s j) (g i) (g j) := by
  have hc' (t : ℝ) (ht : 0 ≤ t) (g h : G) : Continuous (fun y =>
      yukawaSlice m (A + t) y • C (A + t) y g h) :=
    (continuous_packet_yukawaSlice m (add_pos_of_pos_of_nonneg hA ht)).smul
      ((hc g h).comp (continuous_const.prodMk continuous_id))
  apply (hrp.yukawa hm hA).fourier_positive hc' _ p ι c s hs g
  intro t ht g h
  apply ((integrable_yukawaSlice hm (A+t)).mul_const B).mono'
    (hc' t ht g h).aestronglyMeasurable
  filter_upwards with y
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (yukawaSlice_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (hB _ _ _ _) (yukawaSlice_nonneg _ _ _)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
