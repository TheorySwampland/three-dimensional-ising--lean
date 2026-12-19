module

public import StressTensor.IsingIII.Score.Estimate
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite tests witnessing an unbounded quadratic response. Choose the
number of centers first and then one common resolution. The resulting
finite list of pairs is held fixed when taking a lattice limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology
open StressTensor.Shear.Fusion (transport)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
  {R : WightmanFamily 2} {Δ : ℝ} {v : Fin 3 → RealTest}

/-- Every proposed second-moment bound fails on a finite sum of products
of compact magnetic tests, with a single common coefficient. -/
def UnboundedResponse (μ : FieldLaw) (Δ : ℝ) (v : Fin 3 → RealTest) : Prop :=
  ∀ M : ℝ, 0 ≤ M →
    ∃ (m : ℕ) (F G : Fin m → RealTest) (α : ℝ), (∀ i, IsCompactFamily ![F i, G i]) ∧
      M * (∑ i, ∑ j, α ^ 2 * gram μ (F i) (G i) (F j) (G j)) <
        (∑ i, α * response μ Δ v (F i) (G i)) ^ 2

/-- Common sign and positive relative response for one pair shape suffice.
No rate of decay in the distance between centers is needed. -/
theorem unbounded_of_windows (h : IsMagneticCFTLimit ν z μ R Δ)
    {f g : RealTest} {d c : ℝ} (hc : 0 < c) (hd : d = 1 ∨ d = -1)
    (hf : Window f) (hg : Window g) (hfg : 0 < mixedMoment μ ![f, g])
    (hw : ∀ m : ℕ, ∃ p : Fin m → Point 2, Function.Injective p ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ hs : 0 < s, ∀ i : Fin m,
        c * mixedMoment μ ![transport (p i) hs f, transport (p i) hs g] ≤
          d * response μ Δ v (transport (p i) hs f) (transport (p i) hs g)) :
    UnboundedResponse μ Δ v := by
  intro M hM
  let B := |crossing μ f g f g|
  let b := c * mixedMoment μ ![f, g]
  have hb : 0 < b := mul_pos hc hfg
  have hB : 0 ≤ B := abs_nonneg _
  obtain ⟨m, hn⟩ := exists_nat_gt (M * (B + 1) / b ^ 2)
  have hm' : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hn
  have hm := Nat.cast_pos.mp hm'
  obtain ⟨p, hp, hresp⟩ := hw m
  have ht : Tendsto (fun s : Set.Ioi (0 : ℝ) => s.val) atBot (𝓝[>] 0) :=
    (map_coe_Ioi_atBot (0 : ℝ)).le
  have ho := gram_off_diagonal h hf hg hp (inv_pos.mpr hm')
  obtain ⟨s, hso, hsr⟩ := (ho.and (ht.eventually hresp)).exists
  let F (i : Fin m) := transport (p i) s.property f
  let G (i : Fin m) := transport (p i) s.property g
  let r := s.val ^ (2 * Δ)
  let α := r * d
  have hr : 0 < r := Real.rpow_pos_of_pos s.property _
  have hα : α ^ 2 = r ^ 2 := by
    change (r * d) ^ 2 = _
    rcases hd with rfl | rfl <;> ring
  have ha (i : Fin m) : b ≤ α * response μ Δ v (F i) (G i) := by
    have he : r * mixedMoment μ ![F i, G i] = mixedMoment μ ![f, g] :=
      pair_transport h (p i) s.property f g
    calc
      b = r * (c * mixedMoment μ ![F i, G i]) := by
        rw [mul_left_comm r c, he]
      _ ≤ r * (d * response μ Δ v (F i) (G i)) :=
        mul_le_mul_of_nonneg_left (hsr s.property i) hr.le
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨m, F, G, α, ?_, large_response hM hb hm hn _ ha _ ?_ ?_⟩
  · intro i j
    fin_cases j
    · exact transport_compact (p i) s.property hf.compact
    · exact transport_compact (p i) s.property hg.compact
  · intro i
    rw [hα]
    exact (gram_diagonal h hf hg (p i) s.property).trans (le_abs_self _)
  intro i j hij
  rw [hα]
  exact hso i j hij

end StressTensor.IsingIII.Score
end
