module

public import StressTensor.IsingIII.Score.Sparse.Free
public import StressTensor.IsingIII.Fluctuation.Gibbs

/-! Uniform domination of the critical spin law under a single flip.
Its density bound passes from free cubes to all continuous nonnegative
observables on the spin space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTModel.Ising3D
open StressTensor.IsingIII.Fluctuation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (freeBoxMass extendBoxConfig eventually_subset_box)
open scoped Topology

theorem continuous_toggle (S : Finset Site) : Continuous (toggle S) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ S
  · simp only [toggle, ite_eq_left hx]
    exact (continuous_of_discreteTopology (f := fun b : Bool => !b)).comp (continuous_apply x)
  simp only [toggle, ite_eq_right hx]
  exact continuous_apply x

private theorem free_toggle {r : ℕ} (x : Site) (hx : ({x} : Finset Site) ⊆ box r)
    (F : SpinConfiguration → ℝ) (hF : ∀ σ, 0 ≤ F σ) :
    avg (freeBoxMass (r := r) criticalBeta) (fun σ => F (toggle {x} (extendBoxConfig σ))) ≤
      ratioBound criticalBeta *
        avg (freeBoxMass (r := r) criticalBeta) (fun σ => F (extendBoxConfig σ)) := by
  let w : BoxConfig r → ℝ := freeBoxMass criticalBeta
  let A : BoxConfig r → BoxConfig r := boxToggle {x}
  have hi : Function.Involutive A := boxToggle_invol _
  have hb : inside x {x} := by
    intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact close_self _
  let G (σ : BoxConfig r) := w σ * F (toggle {x} (extendBoxConfig σ))
  have he : (∑ σ, G (A σ)) = ∑ σ, G σ := Equiv.sum_comp (hi.toPerm A) G
  change (∑ σ, G σ) ≤ ratioBound criticalBeta * ∑ σ : BoxConfig r, w σ * F (extendBoxConfig σ)
  rw [← he, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  have hw : w (A σ) ≤ ratioBound criticalBeta * w σ :=
    (div_le_iff₀ (mass_pos criticalBeta σ)).mp (ratio_le criticalBeta hb σ)
  have ha : toggle {x} (extendBoxConfig (A σ)) = extendBoxConfig σ :=
    (extend_boxToggle hx (A σ)).symm.trans (congrArg extendBoxConfig (hi σ))
  unfold G
  rw [ha, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (hF _)

theorem integral_toggle_le (ν : CriticalState) (x : Site) (F : SpinConfiguration → ℝ)
    (hc : Continuous F) (hn : ∀ σ, 0 ≤ F σ) :
    (∫ σ, F (toggle {x} σ) ∂ν.val.toMeasure) ≤
      ratioBound criticalBeta * ∫ σ, F σ ∂ν.val.toMeasure := by
  apply le_of_tendsto_of_tendsto (free_tendsto ν (fun σ => F (toggle {x} σ))
    (hc.comp (continuous_toggle _))) ((free_tendsto ν F hc).const_mul _)
  filter_upwards [eventually_subset_box {x}] with r hr
  exact free_toggle x hr F hn

end StressTensor.IsingIII.Score.Sparse
end
