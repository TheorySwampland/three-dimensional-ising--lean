module

public import StressTensor.Route.Polynomial.Regular.Basic
public import StressTensor.Route.Polynomial.Regular.Convergence
import UniqueCFT.Lattice.Even.WickReadoutBound

/-! At a fixed smoothing scale the two windows converge on the same
coupling. The common fourth moment bound applies to any two grids, so
both reflected copies may use arbitrary nearest-site rules. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open MeasureTheory Filter QFTInfra.Foundation
open UniqueCFT UniqueCFT.Transfer UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Separation StressTensor.Route

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel}

theorem bump_bound (r : Seed) (t : ℝ) (ht : 0 < t) (x y : Point 2) :
    |bump r t ht x y| ≤ |t⁻¹ ^ 3| * ‖r.test.toBoundedContinuousFunction‖ := by
  rw [bump_apply, abs_mul]
  exact mul_le_mul_of_nonneg_left (r.test.toBoundedContinuousFunction.norm_coe_le_norm _)
    (abs_nonneg _)

theorem measurable_regular (ν : CriticalState) (p : NormalizationTest) {a : ℝ}
    (P : Grid a) (r : Seed) (t : ℝ) (ht : 0 < t) (g h : Fin 4) (R : ℝ)
    {f : Point 2 → ℝ} (hm : Measurable f) :
    Measurable (regular ν p P r t ht g h R f) := by
  have hq (i : Fin 4) := measurable_bump_readout r t ht ν p (reflectedGrid P i) (R+t) i
  exact ((hm.comp measurable_fst).mul ((hq g).mul (hq h))).stronglyMeasurable.integral_prod_left'
    (μ := localVolume R) |>.measurable

theorem measurable_smooth (r : Seed) (t : ℝ) (ht : 0 < t) (g h : Fin 4) (R : ℝ)
    {f : Point 2 → ℝ} (hm : Measurable f) :
    Measurable (smooth r t ht g h R f) := by
  have hq (i : Fin 4) := measurable_bump_eval r t ht i
  exact ((hm.comp measurable_fst).mul ((hq g).mul (hq h))).stronglyMeasurable.integral_prod_left'
    (μ := localVolume R) |>.measurable

private theorem limit_product {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {u v : ℕ → Ω → ℝ} {U V : Ω → ℝ} (b : ℝ)
    (hu : TendstoInMeasure P u atTop U) (hv : TendstoInMeasure P v atTop V)
    (hm : ∀ n, Measurable (fun ω => b * (u n ω * v n ω))) :
    TendstoInMeasure P (fun n ω => b * (u n ω * v n ω)) atTop
      (fun ω => b * (U ω * V ω)) := by
  refine (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm n).aestronglyMeasurable)).mpr ?_
  intro s hs
  obtain ⟨t, ht, hx⟩ := (hu.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨w, hw, hy⟩ := (hv.comp (hs.comp ht).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨t ∘ w, ht.comp hw, ?_⟩
  filter_upwards [hx, hy] with ω h₁ h₂
  exact ((h₁.comp hw.tendsto_atTop).mul h₂).const_mul _

variable (w : Realization ν p a μ) (P : ∀ n, Grid (a n)) (r : Seed)
    (t : ℝ) (ht : 0 < t) (g h : Fin 4) (R : ℝ) (f : Point 2 → ℝ)

private def readWindow (ν : CriticalState) (p : NormalizationTest) {s : ℝ} (Q : Grid s)
    (r : Seed) (t : ℝ) (ht : 0 < t) (i : Fin 4) (R : ℝ) (x : Point 2) :=
  readout ν p (reflectedGrid Q i) (R+t) (bump r t ht (act i x))

private def sampled (n : ℕ) (z : Point 2 × Coupling.Space) : ℝ :=
  f z.1 * (readWindow ν p (P n) r t ht g R z.1 (w.spin n z.2) *
    readWindow ν p (P n) r t ht h R z.1 (w.spin n z.2))

private def limiting (z : Point 2 × Coupling.Space) : ℝ :=
  f z.1 * (z.2.1 (bump r t ht (act g z.1)) * z.2.1 (bump r t ht (act h z.1)))

private theorem pullback_measurable {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (Y : A → B → ℝ) (u : C → B)
    (hy : Measurable (fun z : A × B => Y z.1 z.2)) (hu : Measurable u) :
    Measurable (fun z : A × C => Y z.1 (u z.2)) := by
  exact hy.comp (measurable_fst.prodMk (hu.comp measurable_snd))

private theorem window_measurable (n : ℕ) :
    Measurable (fun z : Point 2 × Coupling.Space =>
      readWindow ν p (P n) r t ht g R z.1 (w.spin n z.2)) := by
  apply pullback_measurable (readWindow ν p (P n) r t ht g R) (w.spin n)
  · unfold readWindow
    exact measurable_bump_readout r t ht ν p (reflectedGrid (P n) g) (R+t) g
  exact (w.measure n).measurable

private theorem sampled_measurable (hm : Measurable f) (n : ℕ) :
    Measurable (sampled w P r t ht g h R f n) :=
  (hm.comp measurable_fst).mul ((window_measurable w P r t ht g R n).mul
    (window_measurable w P r t ht h R n))

private theorem limiting_measurable (hm : Measurable f) :
    Measurable (limiting r t ht g h f) := by
  have hs : Measurable (fun z : Point 2 × Coupling.Space => (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hy (i : Fin 4) := (measurable_bump_eval r t ht i).comp hs
  exact (hm.comp measurable_fst).mul ((hy g).mul (hy h))

private theorem window_limit (hK : RepresentsSeparatedMoments μ K)
    (hR : 0 < R) (x : Point 2) (hx : ‖x‖ ≤ R) :
    TendstoInMeasure (Coupling.law μ)
      (fun n ω => readWindow ν p (P n) r t ht g R x (w.spin n ω))
      atTop (fun ω => ω.1 (bump r t ht (act g x))) := by
  refine readout_limit w hK (fun n => reflectedGrid (P n) g)
    (add_pos hR ht) (bump_compact r t ht (act g x)) ?_
  intro y hy
  calc
    ‖y‖ = ‖y - act g x + act g x‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - act g x‖ + ‖act g x‖ := norm_add_le _ _
    _ ≤ R + t := by
      rw [act_norm, add_comm R]
      exact add_le_add (bump_support _ _ _ _ _ hy) hx

private theorem sampled_limit (hK : RepresentsSeparatedMoments μ K)
    (hR : 0 < R) (hm : Measurable f) :
    ∀ᵐ x ∂localVolume R, TendstoInMeasure (Coupling.law μ)
      (fun n ω => sampled w P r t ht g h R f n (x,ω)) atTop
      (fun ω => limiting r t ht g h f (x,ω)) := by
  filter_upwards [ae_mem_ball R] with x hx
  have hs (n : ℕ) := (sampled_measurable w P r t ht g h R f hm n).comp
    (f := Prod.mk x) measurable_prodMk_left
  exact limit_product (f x) (window_limit w P r t ht g R hK hR x hx)
    (window_limit w P r t ht h R hK hR x hx) hs

private theorem sampled_square_integrable (hm : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (n : ℕ) :
    Integrable (fun z => sampled w P r t ht g h R f n z ^ 2)
      ((localVolume R).prod (Coupling.law μ)) := by
  let D := |t⁻¹ ^ 3| * ‖r.test.toBoundedContinuousFunction‖
  let E := |(normalization ν p (a n))⁻¹| * ∫ _ : Point 2, D ∂localVolume (R+t)
  have hle (z : Point 2 × Coupling.Space) :
      |sampled w P r t ht g h R f n z| ≤ B * (E * E) := by
    have ha (i : Fin 4) : |readWindow ν p (P n) r t ht i R z.1 (w.spin n z.2)| ≤ E :=
      abs_readout_le ν p (reflectedGrid (P n) i) (R+t)
        (bump_bound r t ht (act i z.1)) (w.spin n z.2)
    simp only [sampled, abs_mul]
    exact mul_le_mul (hb _) (mul_le_mul (ha g) (ha h) (abs_nonneg _)
      ((abs_nonneg _).trans (ha g))) (by positivity) ((abs_nonneg _).trans (hb z.1))
  refine (integrable_const ((B * (E * E))^2)).mono'
    ((sampled_measurable w P r t ht g h R f hm n).pow_const 2).aestronglyMeasurable ?_
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle z) _

private theorem sampled_square_bound (hK : RepresentsSeparatedMoments μ K)
    (hR : 0 < R) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ᵐ x ∂localVolume R,
      (∫ ω, sampled w P r t ht g h R f n (x,ω) ^ 2 ∂Coupling.law μ) ≤ C := by
  let D := |t⁻¹ ^ 3| * ‖r.test.toBoundedContinuousFunction‖
  obtain ⟨C, _, hc⟩ := readout_prod_sq_bound w.limit hK (add_pos hR ht) 2 D
  refine ⟨B ^ 2 * C, ?_⟩
  filter_upwards [hc] with n hn
  refine Eventually.of_forall fun x => ?_
  let i (j : Fin 2) := if j = 0 then g else h
  let X (k : Fin 4) := readWindow ν p (P n) r t ht k R x
  have hs : (∫ σ, (X g σ * X h σ)^2 ∂ν.val.toMeasure) ≤ C := by
    simpa [Fin.prod_univ_two, i, X, readWindow] using
      hn (fun j => reflectedGrid (P n) (i j)) (fun j => bump r t ht (act (i j) x))
        (fun j => (bump r t ht (act (i j) x)).continuous.measurable)
        (fun j => bump_bound r t ht (act (i j) x)) Finset.univ
  have hm (k : Fin 4) : Measurable (X k) :=
    measurable_readout ν p (reflectedGrid (P n) k) (R+t)
      (bump r t ht (act k x)).continuous.measurable
  have he := integral_map (μ := Coupling.law μ) (w.measure n).measurable.aemeasurable
    (((hm g).mul (hm h)).pow_const 2).aestronglyMeasurable
  rw [(w.measure n).map_eq] at he
  simp only [sampled, mul_pow (f x)]
  rw [integral_const_mul]
  have hb' : f x ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb _) _
  exact mul_le_mul hb' (he.symm.le.trans hs) (integral_nonneg fun _ => sq_nonneg _)
    (sq_nonneg _)

theorem regular_limit (w : Realization ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (a n)) (r : Seed) (t : ℝ) (ht : 0 < t) (g h : Fin 4)
    (R : ℝ) (f : Point 2 → ℝ) (hR : 0 < R) (hm : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    TendstoInMeasure (Coupling.law μ)
      (fun n ω => regular ν p (P n) r t ht g h R f (w.spin n ω)) atTop
      (smooth r t ht g h R f ∘ Prod.fst) := by
  obtain ⟨C, hc⟩ := sampled_square_bound w P r t ht g h R f hK hR hb
  have H := tendstoInMeasure_integral_of_square_bound
    (sampled_measurable w P r t ht g h R f hm)
    (limiting_measurable r t ht g h f hm)
    (sampled_limit w P r t ht g h R f hK hR hm)
    (sampled_square_integrable w P r t ht g h R f hm hb) hc
  simpa only [sampled, limiting, readWindow, regular, smooth, Function.comp_def] using H

end StressTensor.Orbit
end
