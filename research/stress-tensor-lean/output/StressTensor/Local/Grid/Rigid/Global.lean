module

public import StressTensor.Local.Grid.Along
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Extend the common Wick envelope by zero to all spatial positions.
It is now independent of any common choice of observation window. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid.Rigid

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Overlap (weightedMoment)

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {W : WightmanFamily 2} {Δ : ℝ} {s L k : ℕ}

def region (L k : ℕ) : Set (Config 2 k) :=
  Set.univ.pi fun _ => Metric.closedBall 0 ((L:ℝ)+1)

theorem off_region (hs : 0 < s) (m : Finset Site) {x : Config 2 k} (hx : x ∉ region L k) :
    tensor ν s L m x = 0 := by
  have ht : ¬ ∀ i, x i ∈ Metric.closedBall 0 ((L:ℝ)+1) :=
    fun he => hx fun i _ => he i
  obtain ⟨i,hi⟩ := not_forall.mp ht
  apply Finset.sum_eq_zero
  intro ω _
  have hz : (∏ j, profile ν s L m ω (x j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (spatial_support hs _ hi)
  rw [hz,mul_zero]

theorem extend (L k : ℕ) {g : Config 2 k → ℝ}
    (hg : MemLp g 2 (configurationVolume (L+1) k)) :
    MemLp ((region L k).indicator g) 2 volume := by
  have hm : MeasurableSet (region L k) :=
    MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  rw [memLp_indicator_iff_restrict hm.nullMeasurableSet]
  rw [configurationVolume,localVolume,← Measure.restrict_pi_pi] at hg
  exact hg

theorem global_envelope (h : IsMagneticCFTLimit ν z μ W Δ) (L k : ℕ) :
    ∃ g : Config 2 k → ℝ, MemLp g 2 volume ∧
      ∀ᶠ s in atTop, ∀ (m : Finset Site) (x : Config 2 k),
        Function.Injective x → |tensor ν s L m x| ≤ g x := by
  obtain ⟨g,hg,hb⟩ := Grid.envelope h L k
  refine ⟨_,extend L k hg,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with s hs hs'
  intro m x hi
  by_cases hx : x ∈ region L k
  · rw [Set.indicator_of_mem hx]
    exact hs m x hi (fun i => by simpa [Metric.mem_closedBall] using hx i (Set.mem_univ i))
  rw [off_region hs' m hx,abs_zero,Set.indicator_of_notMem hx]

end StressTensor.Local.Grid.Rigid
