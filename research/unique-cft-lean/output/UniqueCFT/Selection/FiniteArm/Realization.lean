module

public import UniqueCFT.Selection.FiniteArm.Bound
public import UniqueCFT.Entropy.FiniteArm.Physical

/-!
# Finite pulse tables at almost every physical radius

The short period is charged to three equal straight contacts, with a
single total error. The long cap is evaluated at the same positive step.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter MeasureTheory Real
open UniqueCFT.Entropy UniqueCFT.Entropy.FiniteArm
open Sweep PulseWord PulseWord.Path PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {P : Costs} {α A B D l ε : ℝ} {c : ℝ → ℝ → ℝ → ℝ} {i G : ℝ → ℝ}

/-- An actual spatial table, compared at precisely the two lengths used
in the finite-arm estimate. -/
def TableStep (Ω : H) (P : Costs) (c : ℝ → ℝ → ℝ → ℝ)
    (i G : ℝ → ℝ) (A l ε : ℝ) : Prop :=
  ∀ᵐ s : ℝ, ∃ (b : ℝ) (T : Table Ω (c (exp s)) (2*l*exp s) b),
    cost T.loss (pulses period) + |T.signed (pulses period)| ≤
      3 * c (exp s) (A * (2*l*exp s)) (A * (2*l*exp s)) + 4 * P.short G l ε s ∧
    2 * exp s * b ≤ -(2 * exp s * i (2 * exp s)) + P.cap G l ε s

theorem TableStep.step (h : TableStep Ω P c i G A l ε) (v : Vacuum Ω)
    (hd : ∀ᵐ s : ℝ, Law (c (exp s))) (hl : 0 < l) (hA : 4 ≤ A) :
    Step P (fun R => armLimit (c R)) i G A l ε := by
  filter_upwards [h,hd] with s hs hds
  obtain ⟨b,T,he,hb⟩ := hs
  refine ⟨_,_,_,fixed_table T v hds (by positivity),?_,hb⟩
  have h₀ : 0 ≤ A * (2*l*exp s) := by positivity
  rw [hds.defect h₀ h₀, ← two_mul, ← two_mul] at he
  rw [net, sub_eq_add_neg]
  exact (add_le_add_right (neg_le_abs _) _).trans he

/-- Separate estimates at each short cut imply the aggregate form. -/
theorem TableStep.of_short (v : Vacuum Ω) (hd : ∀ᵐ s : ℝ, Law (c (exp s)))
    (hl : 0 < l) (hA : 4 ≤ A)
    (h : ∀ᵐ s : ℝ, ∃ (b : ℝ) (T : Table Ω (c (exp s)) (2*l*exp s) b),
      Short T.loss T.signed (armLimit (c (exp s))) (A * (2*l*exp s)) (P.short G l ε s) ∧
      2 * exp s * b ≤ -(2 * exp s * i (2 * exp s)) + P.cap G l ε s) :
    TableStep Ω P c i G A l ε := by
  filter_upwards [h,hd] with s hs hds
  obtain ⟨b,T,he,hb⟩ := hs
  refine ⟨b,T,?_,hb⟩
  have h₀ : 0 ≤ A * (2*l*exp s) := by positivity
  rw [hds.defect h₀ h₀, ← two_mul, ← two_mul]
  exact short_cost (fixed_table T v hds (by positivity)).merge he

/-- Assemble all dyadic comparisons directly from the spatial tables. -/
theorem comparison_of_tables {N : ℕ} (v : Vacuum Ω)
    (hd : ∀ᵐ s : ℝ, Law (c (exp s))) (hA : 4 ≤ A)
    (hF : Arms α (fun R => armLimit (c R)))
    (hi : MeanBound α (fun s => exp s * i (2*exp s)) D)
    (hG : Budget α B G)
    (h : ∀ n ≥ N, ∃ ε, Guard (dyadic n) ε ∧ TableStep Ω P c i G A (dyadic n) ε) :
    Comparison P α A B D N (fun R => armLimit (c R)) i G := by
  refine ⟨hF,hi,hG,?_⟩
  intro n hn
  obtain ⟨ε,he,hs⟩ := h n hn
  exact ⟨ε,he,hs.step v hd (dyadic_pos n) hA⟩

end UniqueCFT.Selection.FiniteArm
end
