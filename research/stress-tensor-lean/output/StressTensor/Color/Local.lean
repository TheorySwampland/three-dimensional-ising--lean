module

public import StressTensor.ParityBridge.WindowBase
public import UniqueCFT.Conformal.Radial.Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import StressTensor.Route.Polynomial.Regular.Basic
import StressTensor.Detect.Fold
import UniqueCFT.Field.Coupling.Shift
import Mathlib.Topology.MetricSpace.Thickening

/-! Local measurability survives the limit in probability of the
regularized orbit pairing. All reflected test supports fit in a single
open set for every sufficiently small smoothing radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling UniqueCFT.Radial UniqueCFT.Sampling
open StressTensor.Separation StressTensor.Orbit
open scoped Topology

variable {μ : FieldLaw} {d : Fin 4} {R t : ℝ} {f : Point 2 → ℝ}
    {U : Set (Point 2)} {seed : Seed} {J : TemperedField → ℝ}

theorem bump_subset (seed : Seed) {r : ℝ} (hr : 0 < r) (x : Point 2) :
    tsupport ⇑(bump seed r hr x) ⊆ Metric.closedBall x r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact bump_support _ _ _ _ _ hy

theorem smooth_local (seed : Seed) {r : ℝ} (hr : 0 < r) (g h : Fin 4) (R : ℝ)
    (hf : Continuous f)
    (hs : ∀ x, f x ≠ 0 → ∀ i, Metric.closedBall (act i x) r ⊆ U) :
    Measurable[localField U] (smooth seed r hr g h R f) := by
  let _ : MeasurableSpace TemperedField := localField U
  have hm : Measurable (fun z : Point 2 × TemperedField => f z.1 *
      (z.2 (bump seed r hr (act g z.1)) * z.2 (bump seed r hr (act h z.1)))) := by
    refine measurable_uncurry_of_continuous_of_measurable
      (u := fun x (ω : TemperedField) => f x *
        (ω (bump seed r hr (act g x)) * ω (bump seed r hr (act h x)))) ?_ ?_
    · intro ω
      have hc (i : Fin 4) : Continuous fun x => ω (bump seed r hr (act i x)) := by
        simp_rw [bump_shift seed r hr (act i _)]
        exact (continuous_shift_eval ω _).comp (continuous_act i)
      exact hf.mul ((hc g).mul (hc h))
    intro x
    by_cases hx : f x = 0
    · simp only [hx, zero_mul]
      exact measurable_const
    have he (i : Fin 4) := measurable_eval (bump_compact seed r hr (act i x))
      ((bump_subset seed hr _).trans (hs x hx i))
    exact measurable_const.mul ((he g).mul (he h))
  exact (hm.stronglyMeasurable.integral_prod_left' (μ := localVolume R)).measurable

theorem Window.smoothSum_local (hw : Window d R f) (seed : Seed) (ho : IsOpen U)
    (hu : ∀ i x, x ∈ tsupport f → act i x ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, ∀ hr : 0 < r, r ≤ δ →
      Measurable[localField U] (smoothSum seed r hr d R f) := by
  let K := ⋃ i, act i '' tsupport f
  have hk : IsCompact K := isCompact_iUnion fun i => hw.compact.isCompact.image (continuous_act i)
  have hs : K ⊆ U := Set.iUnion_subset fun i => Set.image_subset_iff.mpr (fun x hx => hu i x hx)
  obtain ⟨δ, hδ, hh⟩ := hk.exists_cthickening_subset_open ho hs
  refine ⟨δ, hδ, fun r hr hle => ?_⟩
  apply Finset.measurable_fun_sum
  intro g _
  refine smooth_local seed hr g _ R hw.continuous ?_
  intro x hx i
  have hi : act i x ∈ K := Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem _ (subset_tsupport f hx)⟩
  exact (Metric.closedBall_subset_closedBall hle).trans
    ((Metric.closedBall_subset_cthickening hi δ).trans hh)

/-- A measurable representative is obtained by taking a pointwise
limsup along the almost surely convergent subsequence. -/
theorem Window.limit_local (hw : Window d R f) (ho : IsOpen U)
    (hu : ∀ i x, x ∈ tsupport f → act i x ∈ U)
    (hJ : ∀ (s : ℕ → ℝ) (hs : ∀ i, 0 < s i), Tendsto s atTop (𝓝 0) →
      TendstoInMeasure μ.toMeasure (fun i => smoothSum seed (s i) (hs i) d R f) atTop J) :
    AEStronglyMeasurable[localField U] J μ.toMeasure := by
  obtain ⟨δ, hδ, hm⟩ := hw.smoothSum_local seed ho hu
  let s (n : ℕ) := min δ ((1 / 2 : ℝ) ^ n)
  have hs (n) : 0 < s n := lt_min hδ (pow_pos (by norm_num) _)
  have ht : Tendsto s atTop (𝓝 0) := squeeze_zero (fun n => (hs n).le)
    (fun _ => min_le_right _ _) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨φ, _, hφ⟩ := (hJ s hs ht).exists_seq_tendsto_ae
  refine ⟨_, (Measurable.limsup (fun n => hm (s (φ n)) (hs _) (min_le_left _ _))).stronglyMeasurable, ?_⟩
  filter_upwards [hφ] with ω hω
  exact hω.limsup_eq.symm

theorem Window.limit_annulus (hw : Window d R f)
    (hf : tsupport f ⊆ outside (Real.exp (-t)) ∩ inside 1)
    (hJ : ∀ (s : ℕ → ℝ) (hs : ∀ i, 0 < s i), Tendsto s atTop (𝓝 0) →
      TendstoInMeasure μ.toMeasure (fun i => smoothSum seed (s i) (hs i) d R f) atTop J) :
    AEStronglyMeasurable[localField (inside 1)] J μ.toMeasure ∧
      AEStronglyMeasurable[localField (outside (Real.exp (-t)))] J μ.toMeasure := by
  have hr : Continuous radius := by unfold radius; fun_prop
  have h : AEStronglyMeasurable[localField (outside (Real.exp (-t)) ∩ inside 1)] J μ.toMeasure := by
    refine hw.limit_local ((isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const))
      ?_ hJ
    intro i x hx
    simpa only [Set.mem_inter_iff, inside, outside, Set.mem_ofPred_eq, act_radius] using hf hx
  exact ⟨h.mono (localField_mono Set.inter_subset_right),
    h.mono (localField_mono Set.inter_subset_left)⟩

end StressTensor.Cone
end
