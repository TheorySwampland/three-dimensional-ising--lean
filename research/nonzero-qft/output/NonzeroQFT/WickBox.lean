module

public import NonzeroQFT.FreeTupleMoment
public import NonzeroQFT.WickPairing
import Mathlib.Logic.Equiv.Fin.Basic

/-! Thermodynamic transfer of the finite free-box Wick inequality. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

/-- Wick domination for the finite free-box Gibbs laws, with each pairing counted
`2^k * k!` times by permutations of the insertion labels. -/
def HasFreeBoxWickBound (β : ℝ) : Prop :=
  ∀ (r k : ℕ) (z : Fin k × Fin 2 → Site), (∀ i, z i ∈ box r) →
    boxExpectation r β .free (fun σ => ∏ i, localSpin .free σ (z i)) ≤
      ((2 : ℝ) ^ k * k.factorial)⁻¹ * ∑ π : Equiv.Perm (Fin k × Fin 2),
        ∏ l : Fin k, boxExpectation r β .free (fun σ =>
          localSpin .free σ (z (π (l, 0))) * localSpin .free σ (z (π (l, 1))))

/-- Every fixed tuple is eventually contained in the free box. Cylinder convergence
transports the finite-box Wick inequality to the infinite-volume free state. -/
theorem HasFreeBoxWickBound.hasSpinWickBound {β : ℝ} {ν : ProbabilityMeasure SpinConfiguration}
    (h : HasFreeBoxWickBound β) (hν : IsFreeBoundaryState β ν) : HasSpinWickBound ν := by
  classical
  intro k z
  let e : Fin (k * 2) ≃ Fin k × Fin 2 := finProdFinEquiv.symm
  have hleft : Tendsto (fun r => boxExpectation r β .free (fun σ => ∏ i, localSpin .free σ (z i)))
      atTop (𝓝 (∫ σ, ∏ i, spinValue σ (z i) ∂ν.toMeasure)) := by
    have hbox {r : ℕ} (σ : BoxConfig r) :
        (∏ i, localSpin .free σ ((z ∘ e) i)) = ∏ i, localSpin .free σ (z i) :=
      e.prod_comp (fun i => localSpin .free σ (z i))
    have hspin (σ : SpinConfiguration) :
        (∏ i, spinValue σ ((z ∘ e) i)) = ∏ i, spinValue σ (z i) :=
      e.prod_comp (fun i => spinValue σ (z i))
    simpa only [hbox, hspin] using hν.tendsto_boxTupleMoment (z ∘ e)
  have hpair (x y : Site) :
      Tendsto (fun r => boxExpectation r β .free (fun σ => localSpin .free σ x * localSpin .free σ y))
        atTop (𝓝 (∫ σ, spinValue σ x * spinValue σ y ∂ν.toMeasure)) := by
    simpa only [Fin.prod_univ_two'] using hν.tendsto_boxTupleMoment (![x, y] : Fin 2 → Site)
  refine le_of_tendsto_of_tendsto hleft
    (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun π _ =>
      tendsto_finsetProd Finset.univ fun l _ => hpair (z (π (l, 0))) (z (π (l, 1))))) ?_
  filter_upwards [eventually_subset_box (Finset.univ.image z)] with r hr
  exact h r k z fun i => hr (Finset.mem_image_of_mem z (Finset.mem_univ i))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
