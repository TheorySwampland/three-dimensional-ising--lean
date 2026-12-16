module

public import IsingI.Barrier.Basic

/-! The positive quadratic separator estimate specialized to two point sources. -/

@[expose] public section
noncomputable section
namespace IsingI.Harnack

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open IsingI.Barrier

/-- A quadratic response on a fixed vertex type. -/
def Response (V : Type*) [Fintype V] : Prop :=
  ∀ {J : V → V → ℝ} {F : Set V} {u v : V → ℝ},
    (∀ i j, 0 ≤ J i j) → 0 ≤ u → 0 ≤ v → Separates J F u v →
    ∃ b : V → ℝ, 0 ≤ b ∧ (∀ i, i ∉ F → b i = 0) ∧
      2 * pair J u v ≤ 2 * pair J b (u + v) - pair J b b

variable {V : Type*} [Fintype V] {J : V → V → ℝ} {F : Set V}

theorem correlation_symm (J : V → V → ℝ) (h : V → ℝ) (i j : V) :
    correlation J h i j = correlation J h j i := by
  unfold correlation
  exact congrArg (average J h) (funext fun σ => mul_comm (sgn (σ i)) (sgn (σ j)))

/-- The same charge pays for both the response and its energy.
The second source can be rescaled before choosing the charge. -/
theorem point_response (hr : Response V) (hJ : ∀ i j, 0 ≤ J i j)
    {a b : V} (hs : ∃ S : Set V, a ∈ S ∧ b ∉ S ∧
      ∀ x y, x ∈ S → y ∉ S → x ∉ F → y ∉ F → J x y = 0 ∧ J y x = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ w : V → ℝ, 0 ≤ w ∧ (∀ i, i ∉ F → w i = 0) ∧
      2 * t * correlation J 0 a b + pair J w w ≤
        2 * (∑ i, w i * correlation J 0 a i) +
          2 * t * (∑ i, w i * correlation J 0 b i) := by
  classical
  obtain ⟨S, ha, hb, hcut⟩ := hs
  let u : V → ℝ := fun i => if i = a then 1 else 0
  let v : V → ℝ := fun i => if i = b then t else 0
  have hu : 0 ≤ u := fun i => ite_nonneg zero_le_one le_rfl
  have hv : 0 ≤ v := fun i => ite_nonneg ht le_rfl
  have hsep : Separates J F u v := by
    refine ⟨S, fun i hi => ite_eq_right ?_, fun i hi => ite_eq_right ?_, hcut⟩
    · exact fun e => hi (e.symm ▸ ha)
    · exact fun e => hb (e ▸ hi)
  obtain ⟨w, hw, hwF, he⟩ := hr hJ hu hv hsep
  refine ⟨w, hw, hwF, ?_⟩
  have h₁ : pair J u v = t * correlation J 0 a b := by
    simp only [pair, u, v, ite_mul, mul_ite, zero_mul, mul_zero, one_mul,
      Fintype.sum_ite_eq']
  have h₂ : pair J w (u+v) = (∑ i, w i * correlation J 0 a i) +
      t * (∑ i, w i * correlation J 0 b i) := by
    simp only [pair, Pi.add_apply, u, v, mul_add, add_mul, Finset.sum_add_distrib,
      mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Fintype.sum_ite_eq', Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [correlation_symm J 0 i a, correlation_symm J 0 i b]
    ring
  rw [h₁, h₂] at he
  linarith only [he]

end IsingI.Harnack
end
