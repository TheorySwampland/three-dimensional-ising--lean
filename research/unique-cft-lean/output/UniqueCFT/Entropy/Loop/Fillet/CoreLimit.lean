module

public import UniqueCFT.Entropy.Loop.Fillet.CoreFinite
import UniqueCFT.Entropy.Loop.TorqueSweep
import Mathlib.Tactic.Linarith

/-! First exhaust the finite conditioning rectangle for a fixed core.
Then exhaust the core itself using the assumed absolute integrability
of the physical flux. The three sides of the rectangle can be sent
to infinity independently. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet.Path

open Set MeasureTheory Filter TwoSided
open scoped Topology

variable {S : Finset Site → ℝ} {f V : ℝ → ℝ → ℝ} {a b M L ε : ℝ}

private theorem rectangles {l q H : ℕ → ℝ} (hl : ∀ n : ℕ, (n:ℝ) < l n)
    (hq : ∀ n : ℕ, (n:ℝ) < q n) (hH : ∀ n : ℕ, (n:ℝ) < H n) :
    FillsPlane (fun n => W (l n) (q n) (H n)) := by
  intro A ha
  filter_upwards [fills_ball A ha] with n hn z hz
  have hu := hn hz
  rw [Metric.mem_ball,dist_zero_right] at hu
  have hx := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hu)
  exact ⟨(neg_lt_neg (hl n)).trans hx.1,hx.2.trans (hq n),
    (Complex.abs_im_le_norm z).trans_lt (hu.trans (hH n))⟩

theorem core_sequence (h : Path f a b) (hs : Submodular S) (hm : SiteBound S M)
    (hv : Measurable (Function.uncurry V))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun u => f u x) (V t x) t)
    (hn : ∀ t ∈ Ioo a b, ∀ x, V t x ∈ Icc 0 L)
    (hi : Integrable (Function.uncurry (flux S f V))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Iio 0))))
    (T : ℝ) {l q H : ℕ → ℝ} (hl : ∀ n : ℕ, (n:ℝ) < l n)
    (hq : ∀ n : ℕ, (n:ℝ) < q n) (hH : ∀ n : ℕ, (n:ℝ) < H n) :
    Tendsto (fun n => core S f a b (l n) (q n) (H n) T) atTop
      (𝓝 (∫ x in Ioo (-T) 0, ∫ t in Ioc a b, flux S f V t x)) := by
  let C (n : ℕ) := W (l n) (q n) (H n)
  have hw (n : ℕ) : Window (C n) := window_W _ _ _
  have hf := rectangles hl hq hH
  let μ := (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo (-T) 0))
  have ht : Tendsto (fun n => ∫ p, cutFlux S f V (C n) p ∂μ) atTop
      (𝓝 (∫ p, Function.uncurry (flux S f V) p ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => L*M)
    · exact fun n => (h.measurable_cutFlux S hv (hw n)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => cutFlux_bound hm hn (C n) T
    exact .of_forall fun p =>
      (tendsto_cutPressure hs hm hw hf (h.below p.1)
        (Complex.mk p.2 (f p.1 p.2))).const_mul (V p.1 p.2)
  have hj : Integrable (Function.uncurry (flux S f V)) μ :=
    hi.mono_measure (Measure.prod_mono
      (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
      (Measure.restrict_mono Ioo_subset_Iio_self le_rfl))
  rw [integral_prod_symm _ hj] at ht
  simp only [Function.uncurry,←integral_Ioc_eq_integral_Ioo (x := a) (y := b)] at ht
  apply ht.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)] with n hn'
  exact (h.core_finite hm hv hd hn (hn'.trans (hl n).le) _ _).symm

theorem core_limit (h : Path f a b) (hs : Submodular S) (hm : SiteBound S M)
    (hv : Measurable (Function.uncurry V))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun u => f u x) (V t x) t)
    (hn : ∃ L, ∀ t ∈ Ioo a b, ∀ x, V t x ∈ Icc 0 L)
    (hi : Integrable (Function.uncurry (flux S f V))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Iio 0)))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∃ N : ℝ, ∀ l q H : ℝ, N < l → N < q → N < H →
      |core S f a b l q H T - (∫ t in Ioc a b, ∫ x in Iio 0, flux S f V t x)| < ε := by
  obtain ⟨L,hn⟩ := hn
  let F := fun x => ∫ t in Ioc a b, flux S f V t x
  let D := fun T : ℝ => Ioo (-T) (0:ℝ)
  have hd' : Monotone D := fun _ _ h => Ioo_subset_Ioo_left (neg_le_neg h)
  have heq : (⋃ T, D T) = Iio 0 := by
    refine Subset.antisymm (iUnion_subset fun _ => Ioo_subset_Iio_self) ?_
    intro x hx
    exact mem_iUnion.mpr ⟨1-x,by linarith,hx⟩
  have hf : IntegrableOn F (⋃ T, D T) := heq.symm ▸ hi.integral_prod_right
  have ht := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioo) hd' hf
  rw [heq] at ht
  rw [integral_integral_swap hi]
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (half_pos he)] with T hT
  by_contra! hc
  choose l q H hl hq hH hg using fun n : ℕ => hc (n:ℝ)
  have hh := h.core_sequence hs hm hv hd hn hi T hl hq hH
  obtain ⟨n,h₁⟩ := (Metric.tendsto_nhds.mp hh (ε/2) (half_pos he)).exists
  have h₂ := (dist_triangle (core S f a b (l n) (q n) (H n) T)
    (∫ x in D T, F x) (∫ x in Iio 0, F x)).trans_lt (add_lt_add h₁ hT)
  rw [Real.dist_eq,add_halves] at h₂
  exact (hg n).not_gt h₂

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet.Path
end
