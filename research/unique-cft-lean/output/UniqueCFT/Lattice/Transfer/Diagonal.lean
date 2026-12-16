module

public import UniqueCFT.Entropy.Transfer.Diagonal
public import UniqueCFT.Lattice.Transfer.Reading
import Mathlib.Tactic.Positivity

/-!
# Positive-distance kernels sampled on one critical realization

The input uses two independent copies of the same coupling. Their
finite readings also stabilize on the joint sample, by Fubini.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Transfer Mixing QFTModel.Ising3D
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : CriticalState} {A B : ℕ → Finset Site} {σ : ℕ → Ω → SpinConfiguration}

def Copies.product [SFinite μ] (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure) :
    Copies (μ.prod μ) ν where
  sample n z := (σ n z.1, σ n z.2)
  law n := (hσ n).prod (hσ n)

def sameSample (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    (A B : ℕ → Finset Site) (n : ℕ) : JointDraw μ (pair ν.val (A n) (B n)) where
  left ω := readPattern (A n) (σ n ω)
  right ω := readPattern (B n) (σ n ω)
  measurable F := (measurable_test _ _ F).comp (hσ n).measurable
  integral F := by
    rw [← integral_map (hσ n).measurable.aemeasurable
      (measurable_test _ _ F).aestronglyMeasurable, (hσ n).map_eq]
    exact integral_test ν.val _ _ F

variable [IsProbabilityMeasure μ]

theorem stable_sameSample (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    (r : Reading ((Copies.product hσ).draw ν A B)) : r.stableOn (sameSample hσ A B) := by
  have hs : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have ht := r.stabilizes.and (hs.quasiMeasurePreserving.ae r.stabilizes)
  obtain ⟨w, hw⟩ := (Measure.ae_ae_of_ae_prod ht).exists
  refine ⟨fun ω => r.x (ω, w), fun ω => r.y (w, ω), ?_⟩
  filter_upwards [hw] with ω hω
  filter_upwards [hω.1, hω.2] with n h₁ h₂
  exact ⟨h₂.1, h₁.2⟩

theorem exists_same_limit (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    {C : ℝ} (hC : 0 ≤ C) (ht : ∀ᶠ n in atTop, CrossRatioBound (pair ν.val (A n) (B n)) C)
    (hr : ∀ δ : ℝ, 0 < δ → ∃ r : Reading ((Copies.product hσ).draw ν A B),
      ∀ᶠ n in atTop, r.error n ≤ δ) :
    ∃ v : Lp ℝ 2 μ,
      Tendsto (fun n => (sameSample hσ A B n).lift (density (pair ν.val (A n) (B n))))
        atTop (𝓝 v) ∧
      TendstoInMeasure μ (fun n ω => density (pair ν.val (A n) (B n))
        (readPattern (A n) (σ n ω)) (readPattern (B n) (σ n ω))) atTop v := by
  obtain ⟨v, hv⟩ := JointDraw.exists_density_limit (sameSample hσ A B)
    ((Copies.product hσ).draw ν A B) (fun _ => pair_nonneg ν.val)
    (fun _ => sum_pair ν.val _ _) hC ht (by
      intro δ hδ
      obtain ⟨r, he⟩ := hr δ hδ
      exact ⟨r, stable_sameSample hσ r, he⟩)
  exact ⟨v, hv, (tendstoInMeasure_of_tendsto_Lp hv).congr_left
    (fun n => (sameSample hσ A B n).lift_ae _)⟩

theorem TestsVanish.same_limit (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    {g : CubicSeparation A B} (h : TestsVanish g (Copies.product hσ)) :
    ∃ v : Lp ℝ 2 μ,
      Tendsto (fun n => (sameSample hσ A B n).lift (density (pair ν.val (A n) (B n))))
        atTop (𝓝 v) ∧
      TendstoInMeasure μ (fun n ω => density (pair ν.val (A n) (B n))
        (readPattern (A n) (σ n ω)) (readPattern (B n) (σ n ω))) atTop v := by
  obtain ⟨d, C, _, hC, hc⟩ := exists_joint_bound ν g.ratio g.ratio_pos
  have hlate := (g.diverges.eventually (eventually_ge_atTop d)).and g.geometry
  have hcr : ∀ᶠ n in atTop, CrossRatioBound (pair ν.val (A n) (B n)) C := by
    filter_upwards [hlate] with n hn
    exact (hc (g.center n) (g.radius n) (g.gap n) hn.1 hn.2.1
      (A n) (B n) hn.2.2.1 hn.2.2.2).1
  refine exists_same_limit hσ (zero_le_one.trans hC) hcr ?_
  intro δ hδ
  obtain ⟨r, ht⟩ := h (δ / (4 * C ^ 2)) (by positivity)
  refine ⟨r, ?_⟩
  filter_upwards [hlate, ht] with n hn he
  have he' := (hc (g.center n) (g.radius n) (g.gap n) hn.1 hn.2.1
    (A n) (B n) hn.2.2.1 hn.2.2.2).2 (r.first n) (r.second n) _ he.1 he.2
  rw [mul_div_cancel₀ _ (by positivity : 4 * C ^ 2 ≠ 0)] at he'
  exact he'

end UniqueCFT.Transfer
end
