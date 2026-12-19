module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import UniqueCFT.Field.ReflectionBump

/-! A single support radius controls every positive normalized product
test about a fixed separated configuration, with arbitrary profiles. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenPair.Window

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

#check @UniqueCFT.tendsto_mixed_moment_of_unit_bump_at

theorem moment_near {μ : FieldLaw} {K : CorrelationKernel} (hK : RepresentsSeparatedMoments μ K)
    {n : ℕ} {z : Config 2 n} (hz : Function.Injective z) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ f : Fin n → RealTest,
      (∀ i y, 0 ≤ f i y) → (∀ i, (∫ y, f i y) = 1) →
      (∀ i y, f i y ≠ 0 → dist y (z i) ≤ r) → |mixedMoment μ f - K n z| ≤ ε := by
  by_contra! hn
  choose f hp hm hs hbad using fun r : Set.Ioi (0 : ℝ) => hn r.val r.property
  have ht := UniqueCFT.tendsto_mixed_moment_of_unit_bump_at hK hz f fun r i =>
    ⟨hp r i, hm r i, fun y hy => Metric.mem_closedBall.mpr (hs r i y hy)⟩
  obtain ⟨r, hr⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  rw [Real.dist_eq] at hr
  exact (hbad r).not_ge hr.le

#check @moment_near
#print axioms moment_near

end StressTensor.IsingIII.EvenPair.Window
