module

public import UniqueCFT.Lattice.Transfer.LikelihoodBound
public import UniqueCFT.Lattice.Transfer.Reading
import Mathlib.Tactic.Linarith

/-!
# From strong convergence of the endpoint projection to a test bound
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory ProbabilityTheory Filter Entropy Entropy.Transfer Entropy.Kosaki
open QFTModel.Ising3D Observation.Gaussian Mixing
open scoped Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : CriticalState} {Z : Ω → Ξ} {σ : ℕ → Ω → SpinConfiguration}
    {A H : ℕ → Finset Site}

structure Sensor (ν : CriticalState) (σ : ℕ → Ω → SpinConfiguration) (μ : Measure Ω)
    (Z : Ω → Ξ) (A H : ℕ → Finset Site) (ε : ℝ) where
  κ : Type
  [finite : Fintype κ]
  K : ℕ → Finset Site
  S : ℕ → SpinConfiguration → EuclideanSpace ℝ κ
  X : Ω → EuclideanSpace ℝ κ
  localSignal : ∀ n, Reads (K n) (S n)
  measurable : Measurable[MeasurableSpace.comap Z mΞ] X
  converges : ∀ᵐ ω ∂μ, Tendsto (fun n => S n (σ n ω)) atTop (𝓝 (X ω))
  reports : ∀ᶠ n in atTop,
    A n ⊆ K n ∧ H n ⊆ K n ∧ ReportGap ν (K n) (A n) (H n) (S n) ε

attribute [instance] Sensor.finite

theorem integral_pair_kernel (ν : CriticalState)
    {A H : Finset Site} (f : Pattern A → ℝ) (g : Pattern H → ℝ) :
    (∫ τ, f (readPattern A τ) * g (readPattern H τ) ∂ν.val.toMeasure) =
      ∑ a, ∑ b, pair ν.val A H a b * f a * g b := by
  rw [integral_test ν.val A H (fun a b => f a * g b)]
  simp only [mul_assoc]

variable {P : ℕ → Type*} {π : ∀ m n, Pattern (A n) → P m}

theorem decorrelation_of_sensors
    (hZ : MeasurePreserving Z μ ρ) (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    (hi : PrefixInvisible (Lp.compMeasurePreservingₗᵢ ℝ Z hZ)
      (fun n => readPattern (A n) ∘ σ n) (fun n => atom ν (A n)) π)
    (h : ∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν σ μ Z A H ε)) :
    Decorrelation (fun n => atom ν (A n)) (fun n => pair ν.val (A n) (H n)) π := by
  intro r m hr hm f g hf hg
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨L⟩ := h _ (half_pos hε)
  let F (n : ℕ) : SpinConfiguration → ℝ := f n ∘ readPattern (A (r n))
  let G (n : ℕ) : SpinConfiguration → ℝ := g n ∘ readPattern (H (r n))
  have lf (n : ℕ) : SpinLocal (A (r n)) (F n) :=
    fun x y hx => congrArg (f n) (reads_pattern _ x y hx)
  have lg (n : ℕ) : SpinLocal (H (r n)) (G n) :=
    fun x y hx => congrArg (g n) (reads_pattern _ x y hx)
  let s (n : ℕ) := L.S (r n) ∘ σ (r n)
  have ms (n : ℕ) : Measurable (s n) :=
    (L.localSignal _).measurable.comp (hσ _).measurable
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun n => s n ω) atTop (𝓝 (L.X ω)) :=
    L.converges.mono fun _ hω => hω.comp hr
  have hzero := signed_likelihood_zero ms (L.measurable.mono hZ.measurable.comap_le le_rfl) ht
    (F := fun n => F n ∘ σ (r n))
    (fun n => (Reads.measurable (lf n)).comp (hσ _).measurable)
    (fun n _ => (hf n).1 _) (by
      intro y
      obtain ⟨u, v, hu, he⟩ := kernel_limit hZ ms L.measurable ht y
      exact hi.integral hr hm hf hu he)
  filter_upwards [hr.eventually L.reports, hzero.eventually_lt_const (half_pos hε)] with n hn hd
  have hb := hn.2.2.pairing hn.1 hn.2.1 (L.localSignal _) (lf n) (lg n)
    (fun _ => (hf n).1 _) (fun _ => hg n _)
  have eq (y : EuclideanSpace ℝ L.κ) :
      (∫ τ, F n τ * kernel (L.S (r n) τ) y ∂ν.val.toMeasure) =
      ∫ ω, (F n ∘ σ (r n)) ω * kernel (s n ω) y ∂μ := by
    rw [← (hσ (r n)).map_eq]
    exact integral_map (hσ _).measurable.aemeasurable
      ((Reads.measurable (lf n)).mul ((continuous_shift_kernel y).measurable.comp
        (L.localSignal _).measurable)).aestronglyMeasurable
  simp_rw [eq] at hb
  rw [Real.dist_eq, sub_zero, ← integral_pair_kernel ν (f n) (g n)]
  exact hb.trans_lt ((add_lt_add_of_le_of_lt le_rfl hd).trans_eq (add_halves ε))

end UniqueCFT.Transfer
end
