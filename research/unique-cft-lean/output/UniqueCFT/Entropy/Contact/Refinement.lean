module

public import UniqueCFT.Entropy.WordPhysical
public import UniqueCFT.Entropy.Contact.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The strip term and the straight-arm slope

The limit of a pulse measurement is bounded by the difference of two
rates. At equality the unnormalized charges themselves tend to zero.
The bound on the arm slope need only hold at the radius under study.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Filter PulseWord PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {D : VonNeumannAlgebra H} {c : ℝ → ℝ → ℝ} {g z : ℝ}

/-- Refinements of a fixed positive-length row, with cap correction
converging to the negative strip rate. -/
structure PulseRow (Ω : H) (D : VonNeumannAlgebra H) (c : ℝ → ℝ → ℝ) (z : ℝ) where
  length : ℝ
  positive : 0 < length
  cost : ℕ → Contact Ω D
  error : ℕ → ℝ
  negligible : Tendsto error atTop (𝓝 0)
  refine : ∀ᶠ n in atTop, Nonempty
    (PulseWord.Path.Refinement c (cost n) length (-z + error n))

namespace PulseRow

theorem bound (p : PulseRow Ω D c z) (v : Vacuum Ω) (hd : ArmLaw c g) :
    ∀ᶠ n in atTop, (p.cost n).amount / (2*p.length) ≤ armSlope c - z + p.error n := by
  filter_upwards [p.refine] with n hn
  obtain ⟨r⟩ := hn
  have hh := (r.limit v hd).bound p.positive hd.tendsto_slope
  linarith only [hh]

theorem strip_le_slope (p : PulseRow Ω D c z) (v : Vacuum Ω) (hd : ArmLaw c g) :
    z ≤ armSlope c := by
  have ht := p.negligible.const_add (armSlope c - z)
  rw [add_zero] at ht
  apply sub_nonneg.mp
  apply ge_of_tendsto ht
  filter_upwards [p.bound v hd] with n hn
  exact (div_nonneg (p.cost n).nonneg (mul_pos two_pos p.positive).le).trans hn

theorem vanishing (p : PulseRow Ω D c z) (v : Vacuum Ω) (hd : ArmLaw c g)
    (he : armSlope c = z) :
    Tendsto (fun n => (p.cost n).amount) atTop (𝓝 0) := by
  have ht := p.negligible.mul_const (2*p.length)
  rw [zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => (p.cost n).nonneg) ?_ ht
  filter_upwards [p.bound v hd] with n hn
  rw [he, sub_self, zero_add] at hn
  exact (div_le_iff₀ (mul_pos two_pos p.positive)).mp hn

end PulseRow

/-- At this disk every positive-length row refined with this rate has
zero terminal loss. Existence of one row and the value of the slope
are included to make the property useful independently of that test. -/
def SaturatedDisk (Ω : H) (D : VonNeumannAlgebra H) (c : ℝ → ℝ → ℝ) (z : ℝ) : Prop :=
  Nonempty (PulseRow Ω D c z) ∧ ArmLaw c z ∧ armSlope c = z ∧
    ∀ p : PulseRow Ω D c z, Tendsto (fun n => (p.cost n).amount) atTop (𝓝 0)

theorem saturatedDisk_of_upper (v : Vacuum Ω) (hd : ArmLaw c g)
    (hr : Nonempty (PulseRow Ω D c z)) (hg : g ≤ z) :
    SaturatedDisk Ω D c z := by
  have h₁ := hr.some.strip_le_slope v hd
  have h₂ := hd.slope_bound
  have he := le_antisymm (h₂.trans hg) h₁
  have eg : g = z := le_antisymm hg (h₁.trans h₂)
  exact ⟨hr, eg ▸ hd, he, fun p => p.vanishing v hd he⟩

end UniqueCFT.Entropy.Sweep
end
