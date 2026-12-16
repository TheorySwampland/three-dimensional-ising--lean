module

public import UniqueCFT.Analysis.HarmonicProfile
public import UniqueCFT.Field.FourPoint
public import UniqueCFT.Field.CoulombPair

/-! The fourth cumulant deficit of a Coulomb field has two independent
upper bounds, one for each of two different partners of the first point.
Harmonicity in that point consequently forces the deficit to vanish. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

private theorem injective_replace_first {x : Config 2 4} (hx : Function.Injective x)
    {q : Point 2} (hq : ∀ i : Fin 3, q ≠ ![x 1, x 2, x 3] i) :
    Function.Injective ![q, x 1, x 2, x 3] := by
  have hq₁ : q ≠ x 1 := hq 0
  have hq₂ : q ≠ x 2 := hq 1
  have hq₃ : q ≠ x 3 := hq 2
  have h₁₂ := hx.ne (show (1 : Fin 4) ≠ 2 by decide)
  have h₁₃ := hx.ne (show (1 : Fin 4) ≠ 3 by decide)
  have h₂₃ := hx.ne (show (2 : Fin 4) ≠ 3 by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem weighted_pair_bound {A : ℝ}
    (h₂ : ∀ u v : Point 2, u ≠ v → K 2 ![u, v] = A / radius (u - v))
    {u v : Point 2} (huv : u ≠ v) {b c : ℝ} (h : b ≤ 2 * (K 2 ![u, v] * c)) :
    b * radius (u - v) ≤ 2 * A * c := by
  have hp := radius_sub_pos huv
  apply (mul_le_mul_of_nonneg_right h hp.le).trans
  rw [h₂ _ _ huv]
  field_simp
  exact le_rfl

/-- The pointwise pairing bounds and harmonicity rule out a connected
four-point deficit for a Coulomb two-point function. -/
theorem fourth_deficit_zero_of_harmonic
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (hm : FourthMomentBound μ)
    {A : ℝ} (h₂ : ∀ u v : Point 2, u ≠ v → K 2 ![u, v] = A / radius (u - v))
    (h₄ : ∀ y : Config 2 4, Function.Injective y →
      laplacian3 (fun u => fourthKernelDeficit K ![u, y 1, y 2, y 3]) (y 0) = 0)
    {x : Config 2 4} (hx : Function.Injective x) :
    fourthKernelDeficit K x = 0 := by
  let U := fun u => fourthKernelDeficit K ![u, x 1, x 2, x 3]
  let v : Fin 3 → Point 2 := ![x 1, x 2, x 3]
  have hx₀ : ∀ i, x 0 ≠ v i := by
    intro i
    fin_cases i <;> apply hx.ne <;> decide
  have hs : U (x 0) = fourthKernelDeficit K x := by
    apply congrArg (fourthKernelDeficit K)
    funext i
    fin_cases i <;> rfl
  rw [← hs]
  refine harmonic_zero_of_two_profiles (u := U) v (hx.ne (show (1 : Fin 4) ≠ 2 by decide))
    ?_ (b := 2 * A * K 2 ![x 2, x 3]) (c := 2 * A * K 2 ![x 1, x 3]) ?_ hx₀
  · intro q hq
    have hi := injective_replace_first hx hq
    exact ⟨contDiffAt_fourthDeficit hμ hK hi, (h₄ _ hi).ge⟩
  · intro q hq
    have hi := injective_replace_first hx hq
    obtain ⟨h0, h1⟩ := hm.kernel hK hi (Equiv.refl _)
    have h2 := (hm.kernel hK hi (Equiv.swap 1 2)).2
    exact ⟨h0, weighted_pair_bound h₂ (show q ≠ x 1 from hq 0) h1,
      weighted_pair_bound h₂ (show q ≠ x 2 from hq 1) h2⟩

/-- This conditional form isolates harmonicity from the global contradiction. -/
theorem not_coulomb_of_harmonic
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (hm : FourthMomentBound μ)
    {A : ℝ} (h₂ : ∀ u v : Point 2, u ≠ v → K 2 ![u, v] = A / radius (u - v))
    (h₄ : ∀ y : Config 2 4, Function.Injective y →
      laplacian3 (fun u => fourthKernelDeficit K ![u, y 1, y 2, y 3]) (y 0) = 0) : False := by
  obtain ⟨x, hx, hp⟩ := exists_fourth_kernel_pos hμ hK
  exact hp.ne' (fourth_deficit_zero_of_harmonic hμ hK hm h₂ h₄ hx)

end UniqueCFT
end
