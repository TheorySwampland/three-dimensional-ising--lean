module

public import UniqueCFT.Entropy.Kosaki.GermLabel
import Mathlib.Tactic.Linarith

/-!
# Extraction preserving successive pairs of indices

A Cauchy obstruction gives a cofinal sequence of bad pairs. Selecting
whole pairs keeps the obstruction, so convergence after such extractions
implies convergence on the original realization.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open MeasureTheory Filter
open scoped Topology

def paired (s : ℕ → ℕ) (n : ℕ) := 2 * s (n / 2) + n % 2

@[simp] theorem paired_even (s : ℕ → ℕ) (n : ℕ) : paired s (2*n) = 2 * s n := by
  simp [paired]

@[simp] theorem paired_odd (s : ℕ → ℕ) (n : ℕ) : paired s (2*n + 1) = 2 * s n + 1 := by
  unfold paired
  rw [show (2*n+1)/2 = n by omega]
  omega

theorem paired_comp (s t : ℕ → ℕ) : paired s ∘ paired t = paired (s ∘ t) := by
  funext n
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨m, hm⟩ := h
    rw [← two_mul] at hm
    simp [hm]
  · obtain ⟨m, hm⟩ := h
    simp [hm]

theorem paired_cofinal {s : ℕ → ℕ} (hs : StrictMono s) : Tendsto (paired s) atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  intro n
  have hb : n / 2 ≤ s (n / 2) := hs.id_le (n / 2)
  unfold paired
  change n ≤ _
  omega

theorem cauchy_of_paired {X : Type*} [PseudoMetricSpace X] {x : ℕ → X}
    (h : ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
      ∃ s : ℕ → ℕ, StrictMono s ∧ CauchySeq (x ∘ r ∘ paired s)) : CauchySeq x := by
  by_contra hn
  rw [Metric.cauchySeq_iff] at hn
  push Not at hn
  obtain ⟨ε, hε, hbad⟩ := hn
  choose i hi j hj hd using hbad
  let r n := if n % 2 = 0 then i (n/2) else j (n/2)
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    unfold r
    have := hi (n/2)
    have := hj (n/2)
    split <;> omega
  obtain ⟨s, _, hs⟩ := h r hr
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs ε hε
  have he := hN (2*N) (by omega) (2*N+1) (by omega)
  simp only [Function.comp_apply, paired_even, paired_odd] at he
  have he₀ : r (2*s N) = i (s N) := by simp [r]
  have he₁ : r (2*s N+1) = j (s N) := by
    unfold r
    rw [ite_eq_right (by omega), show (2*s N+1)/2 = s N by omega]
  rw [he₀, he₁] at he
  exact (hd _).not_gt he

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem paired_measure_subsequence {f : ℕ → ℕ → Ω → ℝ} {g : ℕ → Ω → ℝ}
    (h : ∀ i, TendstoInMeasure μ (f i) atTop (g i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂μ, ∀ i : ℕ,
      ∀ᶠ n in atTop, dist (f i (paired s n) ω) (g i ω) < δ := by
  have h₀ : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by change n ≤ _; omega) tendsto_id
  have h₁ : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by change n ≤ _; omega) tendsto_id
  obtain ⟨u, hu, hleft⟩ := Kosaki.simultaneous_measure_subsequence
    (fun i => (h i).comp h₀) hδ
  obtain ⟨v, hv, hright⟩ := Kosaki.simultaneous_measure_subsequence
    (fun i => (h i).comp (h₁.comp hu.tendsto_atTop)) hδ
  refine ⟨u ∘ v, hu.comp hv, ?_⟩
  filter_upwards [hleft, hright] with ω hl hr
  intro i
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hv.tendsto_atTop.eventually (hl i)).and (hr i))
  filter_upwards [eventually_ge_atTop (2*N)] with n hn
  rcases Nat.even_or_odd n with he | he
  · obtain ⟨m, hm⟩ := he
    rw [← two_mul] at hm
    rw [hm, paired_even]
    exact (hN m (by omega)).1
  obtain ⟨m, hm⟩ := he
  rw [hm, paired_odd]
  exact (hN m (by omega)).2

end UniqueCFT.Entropy.Transfer
end
