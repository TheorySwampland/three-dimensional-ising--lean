module

public import UniqueCFT.Lattice.Transfer.Joint
public import UniqueCFT.Entropy.Transfer.Product
public import UniqueCFT.Entropy.Transfer.Density
import Mathlib.Tactic.Positivity

/-!
# Strong transfer of the complete two-record density

Both records are sampled on independent copies of the prescribed critical
Gibbs state, coupled across scales. The only convergence input concerns
bounded tests and finite observation labels. The exact lattice separator,
the uniform odds comparison, and the L² limit are proved here.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open Filter MeasureTheory Entropy Entropy.Transfer Mixing QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

/-- The separator has bounded diameter in units of the gap. The center,
radius and the two observed finite sets can all vary with the grid. -/
structure CubicSeparation (A B : ℕ → Finset Site) where
  center : ℕ → Site
  radius : ℕ → ℕ
  gap : ℕ → ℕ
  ratio : ℕ
  ratio_pos : 0 < ratio
  diverges : Tendsto gap atTop atTop
  geometry : ∀ᶠ n in atTop,
    radius n ≤ ratio * gap n ∧
    (∀ i ∈ A n, latticeRadius (i - center n) + gap n ≤ radius n) ∧
    ∀ j ∈ B n, radius n + gap n ≤ latticeRadius (j - center n)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ν : CriticalState) {A B : ℕ → Finset Site}

/-- A common coupling of two independent critical spin fields at each scale. -/
structure Copies (μ : Measure Ω) (ν : CriticalState) where
  sample : ℕ → Ω → SpinConfiguration × SpinConfiguration
  law : ∀ n, MeasurePreserving (sample n) μ (ν.val.toMeasure.prod ν.val.toMeasure)

def Copies.draw (Z : Copies μ ν) (A B : ℕ → Finset Site) (n : ℕ) :
    Draw μ (pair ν.val (A n) (B n)) where
  left := fun ω => readPattern (A n) (Z.sample n ω).1
  right := fun ω => readPattern (B n) (Z.sample n ω).2
  measurable F := ((independent ν.val (A n) (B n)).measurable F).comp (Z.law n).measurable
  integral F := by
    let d := independent ν.val (A n) (B n)
    let f := fun ω => F (d.left ω) (d.right ω)
    change (∫ ω, f (Z.sample n ω) ∂μ) = _
    rw [← integral_map (Z.law n).measurable.aemeasurable
      (d.measurable F).aestronglyMeasurable, (Z.law n).map_eq]
    exact d.integral F

variable {ν}

def CubicSeparation.wall (g : CubicSeparation A B) (n : ℕ) :=
  shell (g.center n) (g.radius n)

/-- One common reading leaves little correlation with the intervening
shell in either direction. -/
def TestsVanish (g : CubicSeparation A B) (Z : Copies μ ν) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : Reading (Z.draw ν A B), ∀ᶠ n in atTop,
    TestBound (row (pair ν.val (A n) (B n))) (pair ν.val (A n) (g.wall n)) (r.first n) ε ∧
    TestBound (row (pair ν.val (B n) (A n))) (pair ν.val (B n) (g.wall n)) (r.second n) ε

/-- The density is uniformly positive and normalized on the common
coupling. Its joint-law interpretation is given by Draw.tendsto_joint. -/
theorem TestsVanish.density_limit {g : CubicSeparation A B} {Z : Copies μ ν}
    (h : TestsVanish g Z) :
    ∃ (C : ℝ) (K : Lp ℝ 2 μ), 1 ≤ C ∧ DensityLimit (Z.draw ν A B) C K := by
  obtain ⟨d, C, _, hC, hc⟩ := exists_joint_bound ν g.ratio g.ratio_pos
  have hlate := (g.diverges.eventually (eventually_ge_atTop d)).and g.geometry
  have hcr : ∀ᶠ n in atTop, CrossRatioBound (pair ν.val (A n) (B n)) C := by
    filter_upwards [hlate] with n hn
    exact (hc (g.center n) (g.radius n) (g.gap n) hn.1 hn.2.1
      (A n) (B n) hn.2.2.1 hn.2.2.2).1
  have hpos : 0 < C := zero_lt_one.trans_le hC
  have hp := fun (n : ℕ) => pair_nonneg ν.val (A := A n) (B := B n)
  have h1 := fun (n : ℕ) => sum_pair ν.val (A n) (B n)
  have hr : ∀ δ : ℝ, 0 < δ → ∃ r : Reading (Z.draw ν A B), ∀ᶠ n in atTop, r.error n ≤ δ := by
    intro δ hδ
    obtain ⟨r, ht⟩ := h (δ / (4 * C ^ 2)) (by positivity)
    refine ⟨r, ?_⟩
    filter_upwards [hlate, ht] with n hn he
    have he' := (hc (g.center n) (g.radius n) (g.gap n) hn.1 hn.2.1
      (A n) (B n) hn.2.2.1 hn.2.2.2).2 (r.first n) (r.second n) _ he.1 he.2
    rw [mul_div_cancel₀ _ (by positivity : 4 * C ^ 2 ≠ 0)] at he'
    exact he'
  obtain ⟨K, hk⟩ := Draw.exists_density_limit (Z.draw ν A B) hp h1 hpos.le hcr hr
  exact ⟨C, K, hC, Draw.limit_of_strong (Z.draw ν A B) hp h1 hpos.le hcr hk⟩

end UniqueCFT.Transfer
end
