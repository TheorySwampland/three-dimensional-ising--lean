module

public import UniqueCFT.Lattice.Strip.Window.Density.IndependentLaw
public import UniqueCFT.Lattice.Strip.Window.GermReadBounded
public import UniqueCFT.Lattice.Strip.Window.PositiveLimit
public import UniqueCFT.Lattice.Strip.Window.ScalarLimit

/-!
# Bounded products of two converging readings

The same pair of one-record approximations can be used on a single
sample and on two independent samples. Each product converges in the
corresponding real Hilbert space.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Density

open Filter MeasureTheory Likelihood
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : ℕ → Ω → ℝ} {u v : Ω → ℝ}

theorem strong_of_bound {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ n, Measurable (f n)) (hf : ∀ n ω, |f n ω| ≤ K)
    {x : ℕ → Lp ℝ 2 μ} {y : Lp ℝ 2 μ}
    (hx : ∀ n, x n =ᵐ[μ] f n) (hy : y =ᵐ[μ] u)
    (ht : TendstoInMeasure μ f atTop u) :
    Tendsto x atTop (𝓝 y) := by
  have h1 : MemLp (fun _ : Ω => (1 : ℝ)) 2 μ := memLp_const _
  let e := h1.toLp _
  refine l2_mul_of_measure (m := f) hK (fun n => (hm n).aestronglyMeasurable)
    (.of_forall fun n => .of_forall (hf n)) (tendsto_const_nhds (x := e)) ?_ ht ?_
  · intro n
    filter_upwards [hx n,h1.coeFn_toLp] with ω hw he
    change e ω = 1 at he
    rw [hw,he,mul_one]
  · filter_upwards [hy,h1.coeFn_toLp] with ω hw he
    change e ω = 1 at he
    rw [hw,he,mul_one]

theorem strong_product (hm : ∀ n, Measurable (f n)) (hn : ∀ n, Measurable (g n))
    (hf : ∀ n ω, |f n ω| ≤ 1) (hg : ∀ n ω, |g n ω| ≤ 1)
    (ht : TendstoInMeasure μ f atTop u) (hs : TendstoInMeasure μ g atTop v)
    {x : ℕ → Lp ℝ 2 μ} {y : Lp ℝ 2 μ}
    (hx : ∀ n, x n =ᵐ[μ] fun ω => f n ω * g n ω)
    (hy : y =ᵐ[μ] fun ω => u ω * v ω) :
    Tendsto x atTop (𝓝 y) := by
  have h n : Measurable (fun ω => f n ω * g n ω) := (hm n).mul (hn n)
  apply strong_of_bound zero_le_one h _ hx hy
  · exact binary_in_measure (· * ·) ht hs (fun n => (h n).aestronglyMeasurable)
      (.of_forall fun _ _ _ hx hy => hx.mul hy)
  intro n ω
  rw [abs_mul]
  exact (mul_le_mul (hf n ω) (hg n ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem strong_split_product (hm : ∀ n, Measurable (f n)) (hn : ∀ n, Measurable (g n))
    (hf : ∀ n ω, |f n ω| ≤ 1) (hg : ∀ n ω, |g n ω| ≤ 1)
    (ht : TendstoInMeasure μ f atTop u) (hs : TendstoInMeasure μ g atTop v)
    {x : ℕ → Lp ℝ 2 (μ.prod μ)} {y : Lp ℝ 2 (μ.prod μ)}
    (hx : ∀ n, x n =ᵐ[μ.prod μ] fun ω => f n ω.1 * g n ω.2)
    (hy : y =ᵐ[μ.prod μ] fun ω => u ω.1 * v ω.2) :
    Tendsto x atTop (𝓝 y) := by
  have h₁ : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  exact strong_product (fun n => (hm n).comp h₁.measurable) (fun n => (hn n).comp h₂.measurable)
    (fun n z => hf n z.1) (fun n z => hg n z.2)
    (pullback_measure h₁ hm ht) (pullback_measure h₂ hn hs) hx hy

end UniqueCFT.StripWindow.Density
end
