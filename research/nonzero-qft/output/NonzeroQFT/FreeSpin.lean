module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Centering of a single spin under the free-boundary thermodynamic limit. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Filter
open scoped Topology

private def flipBox (r : ℕ) : BoxConfig r ≃ BoxConfig r where
  toFun σ i := !(σ i)
  invFun σ i := !(σ i)
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

private theorem localSpin_flip {r : ℕ} (σ : BoxConfig r) (x : Site) :
    localSpin .free (flipBox r σ) x = -localSpin .free σ x := by
  by_cases hx : x ∈ box r
  · cases h : σ ⟨x, hx⟩ <;> simp [localSpin, hx, flipBox, h]
  · simp [localSpin, hx]

private theorem weight_flip {r : ℕ} (β : ℝ) (σ : BoxConfig r) :
    weight β .free (flipBox r σ) = weight β .free σ := by
  unfold weight
  congr 2
  apply Finset.sum_congr rfl
  intro x _
  rw [localSpin_flip]
  conv_rhs => rw [← neg_mul_neg (localSpin .free σ _)]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp [localSpin_flip, add_comm]

private theorem cylinder_flip (β : ℝ) (r : ℕ) (sites : Finset Site) (p : ↥sites → Bool) :
    boxCylinderProbability β r sites (fun i => !(p i)) = boxCylinderProbability β r sites p := by
  classical
  unfold boxCylinderProbability boxExpectation
  congr 1
  apply Fintype.sum_equiv (flipBox r)
  intro σ
  rw [weight_flip]
  congr 1
  have hnot (s t : Bool) : ((!s) = t) ↔ (s = !t) := by cases s <;> cases t <;> decide
  simp only [flipBox, Equiv.coe_fn_mk, hnot]

/-- A free thermodynamic limit assigns equal probabilities to a cylinder and its global spin flip. -/
theorem IsFreeBoundaryState.measureReal_cylinder_flip {β : ℝ} {ν : ProbabilityMeasure SpinConfiguration}
    (hν : IsFreeBoundaryState β ν) (sites : Finset Site) (p : ↥sites → Bool) :
    ν.toMeasure.real {σ | ∀ i : ↥sites, σ i.val = !(p i)} =
      ν.toMeasure.real {σ | ∀ i : ↥sites, σ i.val = p i} := by
  exact tendsto_nhds_unique (hν sites (fun i => !(p i)))
    ((hν sites p).congr (fun r => (cylinder_flip β r sites p).symm))

/-- In particular, each spin has mean zero at the critical free state. -/
theorem CriticalState.integral_spinValue (ν : CriticalState) (x : Site) :
    (∫ σ, spinValue σ x ∂ν.val.toMeasure) = 0 := by
  classical
  have h := ν.property.measureReal_cylinder_flip {x} (fun _ => false)
  have hs (b : Bool) :
      {σ : SpinConfiguration | ∀ i : ↥({x} : Finset Site), σ i.val = b} =
      {σ | σ x = b} := by
    ext σ
    constructor
    · exact fun h => h ⟨x, Finset.mem_singleton_self x⟩
    · intro he i
      simpa [Finset.mem_singleton.mp i.property] using he
  change ν.val.toMeasure.real {σ | ∀ i : ↥({x} : Finset Site), σ i.val = true} =
    ν.val.toMeasure.real {σ | ∀ i : ↥({x} : Finset Site), σ i.val = false} at h
  rw [hs, hs] at h
  have hm (b : Bool) : MeasurableSet {σ : SpinConfiguration | σ x = b} := by
    change MeasurableSet ((fun σ : SpinConfiguration => σ x) ⁻¹' {b})
    exact (measurable_pi_apply x) (measurableSet_singleton b)
  have hv : (fun σ => spinValue σ x) =
      {σ : SpinConfiguration | σ x = true}.indicator (fun _ => (1 : ℝ)) -
      {σ : SpinConfiguration | σ x = false}.indicator (fun _ => (1 : ℝ)) := by
    funext σ
    cases hb : σ x <;> simp [spinValue, hb, Set.indicator]
  rw [hv, integral_sub' ((integrable_const _).indicator (hm true))
      ((integrable_const _).indicator (hm false)), integral_indicator (hm true),
      integral_indicator (hm false)]
  simpa using sub_eq_zero.mpr h

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
