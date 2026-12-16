module

public import UniqueCFT.Lattice.Mixing.Test
public import UniqueCFT.Analysis.Joint
import Mathlib.Tactic.Ring

/-!
# Products of local spin tests

A product estimate for a family of patches tensorizes over independent
spin samples. For a two-replica test the second integration leaves a
local nonnegative function of the first spin field.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {ι V W : Type*}

/-- The product of local observables depends on their combined support. -/
theorem SpinLocal.prod_biUnion {I : Finset ι} {S : ι → Finset V}
    {F : ι → (V → Bool) → ℝ} (h : ∀ i ∈ I, SpinLocal (S i) (F i)) :
    SpinLocal (I.biUnion S) (fun σ => ∏ i ∈ I, F i σ) := by
  intro σ τ hστ
  exact Finset.prod_congr rfl fun i hi =>
    h i hi σ τ fun v hv => hστ v (Finset.mem_biUnion.mpr ⟨i, hi, hv⟩)

variable [Fintype V] [Fintype W]

/-- Positive test comparison against the product of the true marginals. -/
def SpinProductBound (J : V → V → ℝ) (g : V → ℝ) (I : Finset ι) (S : ι → Finset V)
    (C : ℝ) : Prop :=
  ∀ F : ι → (V → Bool) → ℝ, (∀ i ∈ I, SpinLocal (S i) (F i)) →
    (∀ i ∈ I, ∀ σ, 0 ≤ F i σ) →
    average J g (fun σ => ∏ i ∈ I, F i σ) ≤ C ^ I.card * ∏ i ∈ I, average J g (F i)

theorem average_nonneg_of_test (J : V → V → ℝ) (g : V → ℝ)
    (F : (V → Bool) → ℝ) (hF : ∀ σ, 0 ≤ F σ) : 0 ≤ average J g F :=
  div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (mass_pos _ _ _).le (hF σ))
    (part_pos J g).le

private theorem average_mono_const {J : V → V → ℝ} {g : V → ℝ}
    {F H : (V → Bool) → ℝ} {C : ℝ} (h : ∀ σ, F σ ≤ C * H σ) :
    average J g F ≤ C * average J g H := by
  rw [average, average, ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (part_pos J g).le
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h σ) (mass_pos _ _ _).le

/-- Tensorization over two independent replicas. Couplings, background
fields and sites may differ. Each factor must be local in each replica. -/
theorem SpinProductBound.replica {J : V → V → ℝ} {g : V → ℝ}
    {K : W → W → ℝ} {h : W → ℝ} {I : Finset ι} {S : ι → Finset V} {T : ι → Finset W}
    {C D : ℝ} (hJ : SpinProductBound J g I S C) (hK : SpinProductBound K h I T D)
    (hD : 0 ≤ D) (F : ι → (V → Bool) → (W → Bool) → ℝ)
    (lS : ∀ i ∈ I, ∀ τ, SpinLocal (S i) (fun σ => F i σ τ))
    (lT : ∀ i ∈ I, ∀ σ, SpinLocal (T i) (F i σ))
    (hF : ∀ i ∈ I, ∀ σ τ, 0 ≤ F i σ τ) :
    average J g (fun σ => average K h (fun τ => ∏ i ∈ I, F i σ τ)) ≤
      (C * D) ^ I.card * ∏ i ∈ I, average J g (fun σ => average K h (F i σ)) := by
  let H := fun i σ => average K h (F i σ)
  have h₁ : ∀ i ∈ I, SpinLocal (S i) (H i) := by
    intro i hi σ σ' he
    exact congrArg (average K h) (funext fun τ => lS i hi τ σ σ' he)
  have h₂ : ∀ i ∈ I, ∀ σ, 0 ≤ H i σ :=
    fun i hi σ => average_nonneg_of_test K h _ (hF i hi σ)
  calc
    _ ≤ D ^ I.card * average J g (fun σ => ∏ i ∈ I, H i σ) :=
      average_mono_const fun σ => hK (fun i => F i σ)
        (fun i hi => lT i hi σ) (fun i hi => hF i hi σ)
    _ ≤ D ^ I.card * (C ^ I.card * ∏ i ∈ I, average J g (H i)) :=
      mul_le_mul_of_nonneg_left (hJ H h₁ h₂) (pow_nonneg hD _)
    _ = _ := by rw [mul_pow, mul_left_comm, mul_assoc]

end UniqueCFT.Mixing
end
