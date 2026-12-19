module

public import StressTensor.IsingIII.Score.Sparse.BalanceWeight
public import StressTensor.IsingIII.Score.Sparse.Bit
public import StressTensor.IsingIII.Score.Sparse.Free

/-! Cancellation of a balanced spin against any continuous function
that ignores the central spin. The finite-box involution pairs the
nonzero contributions exactly before the thermodynamic limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open MeasureTheory Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (freeBoxMass extendBoxConfig eventually_subset_box)
open Fluctuation
open scoped Topology

variable {r : ℕ} {x : Site}

private theorem opposite_spin {σ : SpinConfiguration} {y z : Site} (h : σ y ≠ σ z) :
    spinValue σ z = -spinValue σ y := by
  cases hy : σ y <;> cases hz : σ z <;> simp_all [spinValue]

/-- The balanced pattern gives equal masses on the two central-spin choices. -/
theorem balanced_mass (β : ℝ) (σ : BoxConfig r) (hx : x ∈ box r)
    (hp : ∀ i : Fin 3, x + Pi.single i 1 ∈ box r)
    (hm : ∀ i : Fin 3, x - Pi.single i 1 ∈ box r) (hb : balanced x (extendBoxConfig σ)) :
    freeBoxMass β (boxToggle {x} σ) = freeBoxMass β σ := by
  have he (y : Site) (hy : y ∈ box r) :
      localSpin .free σ y = spinValue (extendBoxConfig σ) y := by
    change localSpin .free σ y =
      if (if h : y ∈ box r then σ ⟨y, h⟩ else false) then 1 else -1
    simp [localSpin, hy]
  have hw : weight β .free (boxToggle {x} σ) = weight β .free σ := by
    refine weight_axis_balance β σ hx hm fun i => ?_
    rw [he _ (hm i), he _ (hp i)]
    exact opposite_spin (hb i)
  change weight β .free (boxToggle {x} σ) / (∑ τ : BoxConfig r, weight β .free τ) =
    weight β .free σ / (∑ τ : BoxConfig r, weight β .free τ)
  rw [hw]

private theorem box_bit_cancel (β : ℝ) (hx : x ∈ box r)
    (hp : ∀ i : Fin 3, x + Pi.single i 1 ∈ box r)
    (hm : ∀ i : Fin 3, x - Pi.single i 1 ∈ box r) (F : SpinConfiguration → ℝ)
    (hi : ∀ σ, F (toggle {x} σ) = F σ) :
    avg (freeBoxMass (r := r) β)
      (fun σ => F (extendBoxConfig σ) * bit x (extendBoxConfig σ)) = 0 := by
  let G (σ : BoxConfig r) := freeBoxMass β σ *
    (F (extendBoxConfig σ) * bit x (extendBoxConfig σ))
  have hc (σ : BoxConfig r) : G (boxToggle {x} σ) = -G σ := by
    unfold G
    rw [extend_boxToggle (Finset.singleton_subset_iff.mpr hx), hi, bit_toggle]
    by_cases hb : balanced x (extendBoxConfig σ)
    · rw [balanced_mass β σ hx hp hm hb, mul_neg, mul_neg]
    simp [bit, hb]
  have hs : ∑ σ : BoxConfig r, G (boxToggle {x} σ) = ∑ σ : BoxConfig r, G σ :=
    Equiv.sum_comp ((boxToggle_invol {x}).toPerm _) G
  simp only [hc, Finset.sum_neg_distrib] at hs
  exact eq_zero_of_neg_eq hs

/-- The balanced spin has zero expectation against every continuous
observable invariant under the central flip. -/
theorem bit_cancel (ν : CriticalState) (x : Site) (F : SpinConfiguration → ℝ)
    (hF : Continuous F) (hi : ∀ σ, F (Fluctuation.toggle {x} σ) = F σ) :
    (∫ σ, F σ * bit x σ ∂ν.val.toMeasure) = 0 := by
  have hbox (y : Site) : ∀ᶠ r : ℕ in atTop, y ∈ box r :=
    (eventually_subset_box {y}).mono fun _ hy => hy (Finset.mem_singleton_self y)
  have hp : ∀ᶠ r : ℕ in atTop, ∀ i : Fin 3, x + Pi.single i 1 ∈ box r :=
    eventually_all.mpr fun _ => hbox _
  have hm : ∀ᶠ r : ℕ in atTop, ∀ i : Fin 3, x - Pi.single i 1 ∈ box r :=
    eventually_all.mpr fun _ => hbox _
  refine tendsto_nhds_unique (free_tendsto ν (fun σ => F σ * bit x σ)
    (hF.mul (continuous_bit x))) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hbox x, hp, hm] with r hx hp' hm'
  exact (box_bit_cancel criticalBeta hx hp' hm' F hi).symm

end StressTensor.IsingIII.Score.Sparse
end
