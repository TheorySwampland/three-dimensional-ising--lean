module

public import UniqueCFT.Lattice.Transfer.Multiple
import Mathlib.Tactic.Ring

/-!
# A finite report estimate supplies a local slot of the critical field

The prior lives on a single finite pattern containing all variables used
in the estimate. The separating boundary lies outside every signal site.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory ProbabilityTheory Entropy Entropy.Transfer Mixing QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ν : CriticalState} {I A H B K : Finset Site} {C ε : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Compare the actual signed pairing with the product of the conditional
means under the specified noisy observation. -/
def ReportGap (ν : CriticalState) (K I H : Finset Site) (S : SpinConfiguration → E)
    (ε : ℝ) : Prop :=
  ∀ u v : SpinConfiguration → ℝ, SpinLocal I u → SpinLocal H v →
    (∀ σ, |u σ| ≤ 1) → (∀ σ, |v σ| ≤ 1) →
    |(∑ x, atom ν K x * record u x * record v x) -
      ∫ y, Sharp.posteriorProduct (atom ν K) (record S) (record u) (record v) y
        ∂stdGaussian E| ≤ ε

theorem ReportGap.screen {S : SpinConfiguration → E}
    (h : ReportGap ν K I H S ε) (hi : I ⊆ A) (ha : A ⊆ K) (hh : H ⊆ K)
    (hs : Reads A S) (hcut : Separates ν.val A H B)
    (hC : 0 < C) (ho : CrossRatioBound (pair ν.val H B) C) :
    Screen ν A H B (spinAverage ν K S (readPattern I)) (readPattern I) S C ε := by
  refine ⟨(reads_pattern I).mono hi, hs, hcut, hC, ho, ?_⟩
  intro f hf g hg
  have hu : SpinLocal I (f ∘ readPattern I) :=
    fun σ τ he => congrArg f (reads_pattern I σ τ he)
  have hv : SpinLocal H (g ∘ readPattern H) :=
    fun σ τ he => congrArg g (reads_pattern H σ τ he)
  have he := signed_spin_gap ν (hs.mono ha) ((reads_pattern I).mono (hi.trans ha))
    (hv.mono hh) hf
  exact (congrArg abs he).trans_le (h _ _ hu hv (fun _ => hf _) (fun _ => hg _))

/-- The shell comparison is obtained uniformly from the geometry, with
no probability lower bound required for a remote spin pattern. -/
theorem exists_screen_constant (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (d : ℕ) (C : ℝ), 1 ≤ d ∧ 1 ≤ C ∧
      ∀ (o : Site) (s R : ℕ), d ≤ R → s ≤ k * R → ∀ A B : Finset Site,
      (∀ i ∈ A, latticeRadius (i - o) < s) →
      (∀ j ∈ B, s + R ≤ latticeRadius (j - o)) →
      Separates ν.val A (shell o s) B ∧ CrossRatioBound (pair ν.val (shell o s) B) C := by
  obtain ⟨d, C, hd, hC, h⟩ := exists_pair_odds ν k hk
  refine ⟨d, C, hd, hC, ?_⟩
  intro o s R hR hs A B ha hb
  refine ⟨separates_shell ν ha (fun j hj => (Nat.le_add_right _ _).trans (hb j hj)), ?_⟩
  apply h o R hR
  · intro i hi
    exact (mem_shell.mp hi).le.trans hs
  intro i hi j hj
  have hdist := IsingI.Harnack.radius_triangle j i o
  rw [mem_shell.mp hi] at hdist
  have := hb j hj
  omega

end UniqueCFT.Transfer
end
