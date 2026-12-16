module

public import UniqueCFT.Conformal.Probe.Displacement
import Mathlib.Tactic.Positivity

/-! The spatial coefficient estimate for all fixed orders, using the
same geometric constants and a posterior law that may depend on the
microscopic mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Observation.Collision Filter Topology

variable {X I ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {B Ω : ι → Type*} [∀ i, MeasurableSpace (B i)] [∀ i, Fintype (Ω i)]
  [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
  {l : Filter ι} {ρ : ∀ i, Measure (B i)} [∀ i, IsProbabilityMeasure (ρ i)]
  {μ : Measure X} [IsAddHaarMeasure μ] {U : Set X} [IsFiniteMeasure (μ.restrict U)]
  {ν : Measure X} [SigmaFinite ν] {p : ∀ i, B i → Ω i → ℝ} {ξ : ∀ i, Ω i → X → ℝ}
  {g : X → ℝ → X} {v : ℝ → X → I → ℝ} {e : I → X} {h : ι → ℝ}
  {s : Regime} {H J C W c K : ℝ} {n : ℕ}

/-- Geometry, endpoint window, and interior estimates for one family of
spatial changes. The endpoint measure ν can cover a larger region than
the original observation window. -/
structure KernelEstimates (l : Filter ι) (ρ : ∀ i, Measure (B i))
    (p : ∀ i, B i → Ω i → ℝ) (ξ : ∀ i, Ω i → X → ℝ)
    (μ ν : Measure X) (U : Set X) (h : ι → ℝ) (e : I → X)
    (g : X → ℝ → X) (v : ℝ → X → I → ℝ) (s : Regime) (H J C c K : ℝ) : Prop where
  positive : ∀ᶠ i in l, 0 < h i
  shrink : Tendsto h l (𝓝 0)
  axis : ∀ j, ‖e j‖ ≤ 1
  measurable : ∀ j, Measurable fun z : ℝ × X => v z.1 z.2 j
  signal : ∀ᶠ i in l, ∀ j, Measurable (ξ i j)
  jacobian : 0 ≤ J
  dose : 0 < c
  moment : 1 ≤ K
  constant : labelConstant K c ≤ C
  endpoint : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Pullback (locations (μ.restrict U) n) (locations ν n) (fun x => positions g x t) (J ^ n)
  window : ∀ᶠ i in l, Window (ρ i) (p i) (ξ i) s.γ c K ν s.l
  interior : ∀ n : ℕ,
    InteriorEstimate l ρ (locations μ n) (Set.univ.pi (fun _ => U))
      h (axes e) (rates v) (positions g) (fun i => kernel (p i) (ξ i) n)
      (J ^ n) (derivativeCost s (Fintype.card I) H C n)

namespace KernelEstimates

variable (hest : KernelEstimates l ρ p ξ μ ν U h e g v s H J C c K)
  (mp : ∀ i j, Measurable fun b => p i b j)
  (hp : ∀ i b j, 0 ≤ p i b j) (hp1 : ∀ i b, ∑ j, p i b j = 1)

include hest mp hp hp1

omit [BorelSpace X] [IsFiniteMeasure (μ.restrict U)] in
theorem endpoints (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ i in l,
      MemLp (fun z => kernel (p i) (ξ i) n z.1 (positions g z.2 t)) 2
        ((ρ i).prod (locations (μ.restrict U) n)) ∧
      (∫ z, kernel (p i) (ξ i) n z.1 (positions g z.2 t) ^ 2
        ∂(ρ i).prod (locations (μ.restrict U) n)) ≤
        kernelRatio s J C ^ n * n.factorial := by
  filter_upwards [hest.signal, hest.window] with i mξ hw
  obtain ⟨hi, hb⟩ := endpoint_bound (mp i) (hp i) (hp1 i) mξ
    hest.dose hest.moment hw (hest.endpoint n t ht)
  refine ⟨hi, hb.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
  have hJ := hest.jacobian
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg labelConstant_nonneg (Real.rpow_nonneg s.pos.le _))
    (mul_le_mul_of_nonneg_right hest.constant (Real.rpow_nonneg s.pos.le _)) 2) hJ

/-- The weighted conditional moment distance satisfies the hypothesis
used by the finite Gaussian mixture series. -/
theorem coefficient {u w : ι → X → ℝ} {a : ι → ℝ} (hw : 1 ≤ W) (hH : 0 ≤ H)
    (hu : ∀ᶠ i in l, ∀ᵐ x ∂μ.restrict U, |u i x| ≤ W)
    (hv : ∀ᶠ i in l, ∀ᵐ x ∂μ.restrict U, |w i x| ≤ W)
    (hd : ∀ᶠ i in l, ∀ᵐ x ∂μ.restrict U, |u i x - w i x| ≤ H)
    (he : ∀ᶠ i in l, Coefficient ((ρ i).prod (locations (μ.restrict U) n))
      (difference (p i) (p i) (profile (ξ i) g (u i) 0) (profile (ξ i) g (w i) 1) n) (a i)) :
    ∀ b > 2 * (1 + kernelFactor s (Fintype.card I)) * H ^ 2 *
      ((2 * W) ^ 2 * kernelRatio s J C) ^ n * n.factorial, ∀ᶠ i in l, a i ≤ b := by
  have h₀ := hest.endpoints mp hp hp1 n 0 (Set.left_mem_Icc.mpr zero_le_one)
  have h₁ := hest.endpoints mp hp hp1 n 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hi : ∀ᶠ i in l, MemLp (displacement (kernel (p i) (ξ i) n) (positions g)) 2
      ((ρ i).prod (locations (μ.restrict U) n)) := by
    filter_upwards [h₀, h₁] with i h0 h1
    exact h1.1.sub h0.1
  have hr : 0 ≤ kernelRatio s J C := mul_nonneg hest.jacobian (sq_nonneg _)
  exact eventually_profile_le hw hH (sq_nonneg _) hr hu hv hd he h₀ hi
    (eventually_displacement_le hest.shrink hest.positive hest.axis hest.jacobian
      hest.measurable (Eventually.of_forall mp) hest.signal hi (hest.interior n))

end KernelEstimates
end UniqueCFT.Probe
end
