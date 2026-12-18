module

public import StressTensor.Color.Transport
public import StressTensor.Color.Weight
public import UniqueCFT.Lattice.FourPoint

/-! Distinct mirror copies need only the two-point cluster estimate.
One crossing pair bounds the entire connected fourth moment, by the
nonnegative-test switching inequality in the magnetic limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory UniqueCFT
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- Assignment of one mirror image to each of the four magnetic slots. -/
def family (c : Assignment) (t : ℝ) (f : Fin 4 → RealTest) (i : Fin 4) :=
  copy (c i) t (f i)

theorem constant_deficit (hμ : IsSubsequentialScalingLimit ν p a μ)
    (g : Fin 4) (t : ℝ) (f : Fin 4 → RealTest) :
    fourthMomentDeficit μ (family (fun _ => g) t f) = fourthMomentDeficit μ f := by
  have hm : mixedMoment μ (family (fun _ => g) t f) = mixedMoment μ f :=
    copy_moment hμ g t f
  simp only [fourthMomentDeficit, family, copy_pair hμ, hm]

theorem crossing (hμ : IsSubsequentialScalingLimit ν p a μ) {c : Assignment}
    (hc : ¬ same c) {f : Fin 4 → RealTest} (hf : ∀ i x, 0 ≤ f i x) :
    Tendsto (fun t : ℝ => fourthMomentDeficit μ (family c t f)) atTop (𝓝 0) := by
  obtain ⟨i, hi⟩ := not_forall.mp hc
  change c i ≠ c 0 at hi
  have hi0 : i ≠ 0 := fun h => hi (congrArg c h)
  let π := Equiv.swap 1 i
  have hπ : c (π 0) ≠ c (π 1) := by
    simpa [π, Equiv.swap_apply_def, hi0.symm] using hi.symm
  have hb (t : ℝ) := fourth_moment_bounds hμ (family c t f)
    (fun j => copy_nonneg (c j) t (hf j)) π
  have hp := (pair_limit hμ (c (π 0)) (c (π 1)) (f (π 0)) (f (π 1))).mul
    (pair_limit hμ (c (π 2)) (c (π 3)) (f (π 2)) (f (π 3)))
  have hu := hp.const_mul 2
  rw [ite_eq_right hπ, zero_mul, mul_zero] at hu
  exact squeeze_zero (fun t => (hb t).1) (fun t => (hb t).2) hu

theorem deficit_limit (hμ : IsSubsequentialScalingLimit ν p a μ) (c : Assignment)
    {f : Fin 4 → RealTest} (hf : ∀ i x, 0 ≤ f i x) :
    Tendsto (fun t : ℝ => fourthMomentDeficit μ (family c t f)) atTop
      (𝓝 (if same c then fourthMomentDeficit μ f else 0)) := by
  by_cases h : same c
  · rw [ite_eq_left h]
    exact tendsto_const_nhds.congr fun t => by
      rw [← constant_deficit hμ (c 0) t f]
      exact congrArg (fourthMomentDeficit μ) (funext fun i => by rw [family, family, h i])
  rw [ite_eq_right h]
  exact crossing hμ h hf

def pairValue (μ : FieldLaw) (c : Assignment) (f : Fin 4 → RealTest) (i j : Fin 4) : ℝ :=
  if c i = c j then mixedMoment μ ![f i, f j] else 0

def fourthValue (μ : FieldLaw) (c : Assignment) (f : Fin 4 → RealTest) : ℝ :=
  pairValue μ c f 0 1 * pairValue μ c f 2 3 +
  pairValue μ c f 0 2 * pairValue μ c f 1 3 +
  pairValue μ c f 0 3 * pairValue μ c f 1 2 -
  (if same c then fourthMomentDeficit μ f else 0)

/-- Only within-copy pairings and entirely within-copy cumulants remain. -/
theorem family_limit (hμ : IsSubsequentialScalingLimit ν p a μ) (c : Assignment)
    {f : Fin 4 → RealTest} (hf : ∀ i x, 0 ≤ f i x) :
    Tendsto (fun t : ℝ => mixedMoment μ (family c t f)) atTop (𝓝 (fourthValue μ c f)) := by
  have h (i j : Fin 4) : Tendsto (fun t : ℝ =>
      mixedMoment μ ![family c t f i, family c t f j]) atTop (𝓝 (pairValue μ c f i j)) :=
    pair_limit hμ (c i) (c j) (f i) (f j)
  have ht := ((((h 0 1).mul (h 2 3)).add ((h 0 2).mul (h 1 3))).add
    ((h 0 3).mul (h 1 2))).sub (deficit_limit hμ c hf)
  exact ht.congr fun t => sub_sub_cancel _ _

theorem fourth_sum (μ : FieldLaw) (f : Fin 4 → RealTest) :
    (∑ c : Assignment, coeff c * fourthValue μ c f) = fourthMomentDeficit μ f / 64 := by
  simp only [fourthValue, pairValue, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [same_sum, pairing_zero 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    pairing_zero 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    pairing_zero 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
  ring

end StressTensor.Color
end
