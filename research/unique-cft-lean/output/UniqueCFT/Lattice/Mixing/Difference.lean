module

public import UniqueCFT.Lattice.Mixing.Moment
public import UniqueCFT.Lattice.Mixing.Replica
public import UniqueCFT.Lattice.Mixing.Odd
public import UniqueCFT.Lattice.Mixing.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even tests as two odd observables

Subtracting the values on the two replicas produces a test odd in the
disagreement spins. Global spin symmetry of the original test makes the
same difference odd in the agreement spins as well.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph
open UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Half of the replica difference preserves a uniform bound of one. -/
def differenceTest (F : (V → Bool) → ℝ) (σ τ : V → Bool) : ℝ :=
  (F σ - F τ) / 2

/-- Read a test on the two replicas in a fixed agreement sector. -/
def readSector (S : Finset V) (K : (V → Bool) → (V → Bool) → ℝ)
    (σ τ : V → Bool) : ℝ :=
  K (merge S σ τ) (merge S σ (fun v => !τ v))

variable {U W : Finset V} {F H : (V → Bool) → ℝ}

omit [Fintype V] in
private lemma merge_congr (S : Finset V) {σ τ σ' τ' : V → Bool}
    (hσ : ∀ v ∈ U, σ v = σ' v) (hτ : ∀ v ∈ U, τ v = τ' v) :
    ∀ v ∈ U, merge S σ τ v = merge S σ' τ' v := by
  intro v hv
  simp only [merge, hσ v hv, hτ v hv]

omit [Fintype V] in
lemma readSector_difference_local (S : Finset V) (h : SpinLocal U F) :
    PairLocal U (readSector S (differenceTest F)) := by
  intro σ τ σ' τ' hσ hτ
  unfold readSector differenceTest
  rw [h _ _ (merge_congr S hσ hτ),
    h _ _ (merge_congr S hσ (τ := fun v => !τ v) (τ' := fun v => !τ' v)
      (fun v hv => congrArg Bool.not (hτ v hv)))]

omit [Fintype V] in
lemma difference_odd_right (S : Finset V) (F : (V → Bool) → ℝ) (σ τ : V → Bool) :
    readSector S (differenceTest F) σ (fun v => !τ v) =
      -readSector S (differenceTest F) σ τ := by
  simp only [readSector, differenceTest, Bool.not_not]
  ring

omit [Fintype V] in
lemma difference_odd_left (S : Finset V) (he : ∀ σ, F (fun v => !σ v) = F σ)
    (σ τ : V → Bool) :
    readSector S (differenceTest F) (fun v => !σ v) τ =
      -readSector S (differenceTest F) σ τ := by
  have h₁ : merge S (fun v => !σ v) τ = fun v => !(merge S σ (fun x => !τ x) v) := by
    funext v
    by_cases hv : v ∈ S <;> simp [merge, hv]
  have h₂ : merge S (fun v => !σ v) (fun x => !τ x) = fun v => !(merge S σ τ v) := by
    funext v
    by_cases hv : v ∈ S <;> simp [merge, hv]
  unfold readSector differenceTest
  rw [h₁, h₂, he, he]
  ring

omit [Fintype V] [DecidableEq V] in
lemma difference_abs_le (hf : ∀ σ, |F σ| ≤ 1) (σ τ : V → Bool) :
    |differenceTest F σ τ| ≤ 1 := by
  rw [differenceTest, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith only [abs_sub (F σ) (F τ), hf σ, hf τ]

variable (g : Graph V E) (D : Finset V)

/-- Unnormalized two-replica integral relative to independent fair spins. -/
def twoMoment (K : (V → Bool) → (V → Bool) → ℝ) : ℝ :=
  spinAvg (fun σ => spinAvg (fun τ => weight g D σ * weight g D τ * K σ τ))

lemma twoMoment_product (F H : (V → Bool) → ℝ) :
    twoMoment g D (fun σ τ => F σ * H τ) =
      (g.Z D 0) ^ 2 * (DSS.average (Wiring.couplingOn g D) 0 F *
        DSS.average (Wiring.couplingOn g D) 0 H) := by
  unfold twoMoment
  simp_rw [mul_mul_mul_comm (Mirror.weight g D _) (Mirror.weight g D _) (F _) (H _), spinAvg_mul_left, spinAvg_mul_right]
  rw [spinAvg_eq_average, spinAvg_eq_average]
  ring

omit [DecidableEq E] in
private lemma twoMoment_half_sub (K L : (V → Bool) → (V → Bool) → ℝ) :
    twoMoment g D (fun σ τ => (K σ τ - L σ τ) / 2) =
      (twoMoment g D K - twoMoment g D L) / 2 := by
  simp only [twoMoment, spinAvg, div_eq_mul_inv, ← mul_assoc, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, sub_mul]
  ring

lemma twoMoment_difference (F H : (V → Bool) → ℝ) :
    twoMoment g D (fun σ τ => differenceTest F σ τ * H σ) =
      (g.Z D 0) ^ 2 *
        ((DSS.average (Wiring.couplingOn g D) 0 (fun σ => F σ * H σ) -
          DSS.average (Wiring.couplingOn g D) 0 F * DSS.average (Wiring.couplingOn g D) 0 H) / 2) := by
  have h := twoMoment_half_sub g D (fun σ _ => F σ * H σ * 1) (fun σ τ => H σ * F τ)
  rw [twoMoment_product g D (fun σ => F σ * H σ) (fun _ => 1),
    twoMoment_product g D H F, DSS.average_const] at h
  have hf : (fun σ τ => differenceTest F σ τ * H σ) =
      (fun σ τ => (F σ * H σ * 1 - H σ * F τ) / 2) := by
    funext σ τ
    unfold differenceTest
    ring
  rw [hf, h]
  ring

lemma sector_difference_bound (S : Finset V)
    (hf : ∀ σ, |F σ| ≤ 1) (hh : ∀ σ, |H σ| ≤ 1)
    (lf : SpinLocal U F) (lh : SpinLocal W H) (he : ∀ σ, F (fun v => !σ v) = F σ) :
    |spinAvg (fun σ => spinAvg (fun τ =>
      weight (doubled g) S σ * weight (doubled g) (D \ S) τ *
        readSector S (fun σ τ => differenceTest F σ τ * H σ) σ τ))| ≤
      (doubled g).Z S 0 * (doubled g).Z (D \ S) 0 *
        (fkConnection (doubled g) S U W * fkConnection (doubled g) (D \ S) U W) := by
  rw [weight_eq, weight_eq]
  exact fk_odd_pair (doubled g) (doubled g) S (D \ S) U W
    (readSector S (differenceTest F)) (fun σ τ => H (merge S σ τ))
    (fun _ _ => difference_abs_le hf _ _) (fun _ _ => hh _)
    (readSector_difference_local S lf) (fun _ _ _ _ hσ hτ => lh _ _ (merge_congr S hσ hτ))
    (difference_odd_left S he) (difference_odd_right S F)

end UniqueCFT.Mixing

end
