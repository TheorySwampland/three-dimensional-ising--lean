module

public import UniqueCFT.Model.Cost
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-!
# Good radii on both sides of almost every point of the graph

For each rational value interval, its inverse image among the good
radii has only countably many one-sided isolated points. The entire
argument applies to an arbitrary real function, with no measurability
assumption on that function.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set MeasureTheory Real Selection
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

private theorem two_sided (S : Set ℝ) :
    ∀ᵐ x : ℝ, x ∈ S → (𝓝[S ∩ Iio x] x).NeBot ∧ (𝓝[S ∩ Ioi x] x).NeBot := by
  have hl : ∀ᵐ x : ℝ, x ∉ {x ∈ S | 𝓝[S ∩ Iio x] x = ⊥} := by
    simpa only [ae_iff, not_not, mem_ofPred_eq] using
      (countable_setOfPred_isolated_left_within (s := S)).measure_zero (volume : Measure ℝ)
  have hr : ∀ᵐ x : ℝ, x ∉ {x ∈ S | 𝓝[S ∩ Ioi x] x = ⊥} := by
    simpa only [ae_iff, not_not, mem_ofPred_eq] using
      (countable_setOfPred_isolated_right_within (s := S)).measure_zero (volume : Measure ℝ)
  filter_upwards [hl,hr] with x hx hy
  exact fun h => ⟨⟨fun he => hx ⟨h,he⟩⟩,⟨fun he => hy ⟨h,he⟩⟩⟩

theorem ae_graph_neighbors (f : ℝ → ℝ) {P : ℝ → Prop}
    (hP : ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)), P R) :
    ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)), ∀ κ : ℝ, 0 < κ →
      (∃ S ∈ Ioo (R-κ) R, 0 < S ∧ P S ∧ |f S-f R| < κ) ∧
      (∃ S ∈ Ioo R (R+κ), 0 < S ∧ P S ∧ |f S-f R| < κ) := by
  let A (a b : ℚ) := {r : ℝ | 0 < r ∧ P r ∧ f r ∈ Ioo (a:ℝ) (b:ℝ)}
  have ht : ∀ᵐ x : ℝ, ∀ a b : ℚ, x ∈ A a b →
      (𝓝[A a b ∩ Iio x] x).NeBot ∧ (𝓝[A a b ∩ Ioi x] x).NeBot :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => two_sided _
  filter_upwards [hP,ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae ht] with R hR hr h
  intro κ hκ
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (sub_lt_self (f R) hκ)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (lt_add_of_pos_right (f R) hκ)
  obtain ⟨hl,hu⟩ := h a b ⟨hr,hR,ha',hb⟩
  have he {S} (hs : S ∈ A a b) : 0 < S ∧ P S ∧ |f S - f R| < κ :=
    ⟨hs.1,hs.2.1,abs_lt.mpr ⟨by linarith only [hs.2.2.1,ha],
      by linarith only [hs.2.2.2,hb']⟩⟩
  constructor
  · have h₁ : ∀ᶠ S in 𝓝[A a b ∩ Iio R] R, R-κ < S :=
      (eventually_gt_nhds (sub_lt_self R hκ)).filter_mono nhdsWithin_le_nhds
    obtain ⟨S,hS,hA,hB⟩ := (h₁.and eventually_mem_nhdsWithin).exists
    exact ⟨S,⟨hS,hB⟩,he hA⟩
  · have h₂ : ∀ᶠ S in 𝓝[A a b ∩ Ioi R] R, S < R+κ :=
      (eventually_lt_nhds (lt_add_of_pos_right R hκ)).filter_mono nhdsWithin_le_nhds
    obtain ⟨S,hS,hA,hB⟩ := (h₂.and eventually_mem_nhdsWithin).exists
    exact ⟨S,⟨hB,hS⟩,he hA⟩

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ}
    {t : ℕ → ℝ} {μ : FieldLaw} {y x : ℝ}

theorem BalancedTangent.left_radius (h : BalancedTangent ν p α t μ y x) (hα : 0 < α) :
    ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)), ∀ κ : ℝ, 0 < κ →
      ∃ S ∈ Ioo (R-κ) R, 0 < S ∧ contactEnvelope ν t (log S) ≠ ⊤ ∧
        |envelopeCost ν t (log S)-envelopeCost ν t (log R)| < κ :=
  (ae_graph_neighbors (fun R => envelopeCost ν t (log R))
    (log_quasiMeasurePreserving.tendsto_ae.eventually (h.envelope_finite hα))).mono
    fun _ h κ hκ => (h κ hκ).1

theorem BalancedTangent.right_radius (h : BalancedTangent ν p α t μ y x) (hα : 0 < α) :
    ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)), ∀ κ : ℝ, 0 < κ →
      ∃ S ∈ Ioo R (R+κ), 0 < S ∧ contactEnvelope ν t (log S) ≠ ⊤ ∧
        |envelopeCost ν t (log S)-envelopeCost ν t (log R)| < κ :=
  (ae_graph_neighbors (fun R => envelopeCost ν t (log R))
    (log_quasiMeasurePreserving.tendsto_ae.eventually (h.envelope_finite hα))).mono
    fun _ h κ hκ => (h κ hκ).2

end UniqueCFT
end
