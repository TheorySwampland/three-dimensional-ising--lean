module

public import UniqueCFT.Lattice.Strip.Window.Pair
public import UniqueCFT.Lattice.Strip.Window.Trial
import Mathlib.Tactic.Linarith

/-! From trial recovery and weak localization to fixed-window information.

For each subsequence the finite Gibbs boxes can be chosen arbitrarily
large, after specifying the accuracy needed at each index. A further
subsequence may be used to realize the trials. The two sides do not need
to use the same finite boxes or the same further subsequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Mutual Kosaki PulseWord.Algebra QFTModel.Ising3D Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Inner approximation on a cofinal selection of finite Gibbs boxes. -/
def Recovers (P : ℕ → Pair) (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ b : ℕ → ℕ,
    ∃ ψ m : ℕ → ℕ, StrictMono ψ ∧ (∀ n, b (ψ n) ≤ m n) ∧
      InnerTrials (fun n => (P (φ (ψ n))).joint (m n)) Ω A B

/-- Localization of bounded tests on a cofinal selection of boxes. -/
def Locates (P : ℕ → Pair) (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ b : ℕ → ℕ,
    ∃ ψ m : ℕ → ℕ, StrictMono ψ ∧ (∀ n, b (ψ n) ≤ m n) ∧
      OuterTrials (fun n => (P (φ (ψ n))).joint (m n)) Ω A B

variable {P Q : ℕ → Pair} {Ω : H} {A B : VonNeumannAlgebra H} {C C' y : ℝ}

/-- Recovery on a larger sampled region ensures that the continuum
resolvent of the enlarged algebra has a finite integral. -/
theorem Recovers.integrable (hi : Recovers P Ω A B) (hΩ : ‖Ω‖ = 1)
    (hb : Controlled P C) : IntegrableOn (integrand (resolvent Ω A B)) (Ioi 0) := by
  unfold Controlled at hb
  obtain ⟨φ, hφ, hh⟩ := extraction_of_frequently_atTop hb.frequently
  choose b h₁ using fun n => eventually_atTop.mp (hh n)
  obtain ⟨ψ, m, _, hm, he⟩ := hi φ hφ b
  exact he.integrable hΩ (fun n => (P (φ (ψ n))).positive (m n))
    (fun n => (P (φ (ψ n))).trace_one (m n)) (fun n => h₁ _ _ (hm n))

/-- An inner estimate for every strict lower target. -/
theorem lower (ν : CriticalState) (hΩ : ‖Ω‖ = 1) (hb : Controlled P C)
    (hi : Recovers P Ω A B) (hy : y < mutualInfo Ω A B) :
    ∀ᶠ n in atTop, y < (P n).cost ν := by
  obtain ⟨z, hz, hz'⟩ := exists_between hy
  by_contra hn
  unfold Controlled at hb
  obtain ⟨φ, hφ, hbad⟩ :=
    extraction_of_frequently_atTop ((not_eventually.mp hn).and_eventually hb)
  obtain ⟨b, h₁⟩ := thresholds (P := P ∘ φ) ν (sub_pos.mpr hz) (fun n => (hbad n).2)
  obtain ⟨ψ, m, _, hm, he⟩ := hi φ hφ b
  have hs := inner_eventually hΩ (fun n => (P (φ (ψ n))).positive (m n))
    (fun n => (P (φ (ψ n))).trace_one (m n)) (fun n => (h₁ _ _ (hm n)).2.1) he hz'
  obtain ⟨k, hk⟩ := hs.exists
  have ha := (abs_lt.mp (h₁ _ _ (hm k)).2.2).2
  apply (hbad (ψ k)).1
  simp only [Function.comp_apply] at ha
  linarith only [ha, hk]

/-- An outer estimate with an independently supplied finite integral. -/
theorem upper_of_integrable (ν : CriticalState) (hΩ : ‖Ω‖ = 1) (hb : Controlled P C)
    (ho : Locates P Ω A B) (hf : IntegrableOn (integrand (resolvent Ω A B)) (Ioi 0))
    (hy : mutualInfo Ω A B < y) : ∀ᶠ n in atTop, (P n).cost ν < y := by
  obtain ⟨z, hz, hz'⟩ := exists_between hy
  by_contra hn
  unfold Controlled at hb
  obtain ⟨φ, hφ, hbad⟩ :=
    extraction_of_frequently_atTop ((not_eventually.mp hn).and_eventually hb)
  obtain ⟨b, h₁⟩ := thresholds (P := P ∘ φ) ν (sub_pos.mpr hz') (fun n => (hbad n).2)
  obtain ⟨ψ, m, _, hm, he⟩ := ho φ hφ b
  have hs := outer_eventually hΩ (fun n => (P (φ (ψ n))).positive (m n))
    (fun n => (P (φ (ψ n))).trace_one (m n)) (fun n => (h₁ _ _ (hm n)).2.1) he hf hz
  obtain ⟨k, hk⟩ := hs.exists
  have ha := (abs_lt.mp (h₁ _ _ (hm k)).2.2).1
  apply (hbad (ψ k)).1
  simp only [Function.comp_apply] at ha
  linarith only [ha, hk]

/-- The auxiliary pair `Q` only has to recover trials in the upper
algebras. It can be geometrically larger than `P`. -/
theorem upper (ν : CriticalState) (hΩ : ‖Ω‖ = 1) (hb : Controlled P C)
    (ho : Locates P Ω A B) (hb' : Controlled Q C') (hi : Recovers Q Ω A B)
    (hy : mutualInfo Ω A B < y) : ∀ᶠ n in atTop, (P n).cost ν < y :=
  upper_of_integrable ν hΩ hb ho (hi.integrable hΩ hb') hy

end UniqueCFT.StripWindow
end
