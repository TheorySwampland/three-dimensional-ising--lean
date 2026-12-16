module

public import UniqueCFT.Lattice.Mixing.Expansion
public import NonGaussianQFT.Current.MarkBasic
import IsingI.PositiveCurrent.Zero
import Mathlib.Tactic.Linarith

/-!
# Cancellation by cluster reversal

Reversing the components meeting the first block preserves each alignment
constraint. If none meets the second block, an odd test on the first block
is cancelled without changing a test on the second.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Flip a specified set of spin coordinates. -/
def reverseSpin (L : Finset V) (σ : V → Bool) : V → Bool :=
  fun v => if v ∈ L then !σ v else σ v

omit [Fintype V] in
lemma reverseSpin_involutive (L : Finset V) : Function.Involutive (reverseSpin L) := by
  intro σ
  funext v
  by_cases h : v ∈ L <;> simp [reverseSpin, h]

variable (g : Graph V E)

omit [DecidableEq E] in
lemma fkConnects_iff (U W : Finset V) (B : Finset E) :
    fkConnects g U W B ↔ ¬ Disjoint (g.reached B U) W := by
  rw [Finset.not_disjoint_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨y, g.mem_reached.mpr ⟨x, hx, g.mem_cluster.mpr hxy⟩, hy⟩
  · rintro ⟨y, hyr, hy⟩
    obtain ⟨x, hx, hxy⟩ := g.mem_reached.mp hyr
    exact ⟨x, hx, y, hy, g.mem_cluster.mp hxy⟩

omit [DecidableEq E] in
lemma fkAligned_reverse (B : Finset E) (U : Finset V) (σ : V → Bool) :
    fkAligned g B (reverseSpin (g.reached B U) σ) ↔ fkAligned g B σ := by
  unfold fkAligned
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  by_cases hl : g.left e ∈ g.reached B U
  · simp [reverseSpin, hl, (g.reached_closed U he).mp hl]
  · simp [reverseSpin, hl, mt (g.reached_closed U he).mpr hl]

lemma spinAvg_abs_le (F G : (V → Bool) → ℝ) (h : ∀ σ, |F σ| ≤ G σ) :
    |spinAvg F| ≤ spinAvg G := by
  unfold spinAvg
  rw [abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ Fintype.card V)]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun σ _ => h σ)) (by positivity)

lemma spinAvg_mul_right (F : (V → Bool) → ℝ) (c : ℝ) :
    spinAvg (fun σ => F σ * c) = spinAvg F * c := by
  rw [spinAvg, spinAvg, ← Finset.sum_mul, div_mul_eq_mul_div]

lemma spinAvg_mul_left (c : ℝ) (F : (V → Bool) → ℝ) :
    spinAvg (fun σ => c * F σ) = c * spinAvg F := by
  rw [spinAvg, spinAvg, ← Finset.mul_sum, mul_div_assoc]

lemma spinAvg_weight_abs_le (D : Finset V) (F : (V → Bool) → ℝ) {c : ℝ}
    (h : ∀ σ, |F σ| ≤ c) :
    |spinAvg (fun σ => g.fieldWeight D 0 1 0 σ * F σ)| ≤ g.Z D 0 * c := by
  rw [← g.zeroPartition 0 D, ← spinAvg_mul_right]
  apply spinAvg_abs_le
  intro σ
  have hp : 0 ≤ g.fieldWeight D 0 1 0 σ := (Real.exp_pos _).le
  rw [abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (h σ) hp

omit [DecidableEq E] in
lemma aligned_spinAvg_zero (B : Finset E) (U : Finset V) (F : (V → Bool) → ℝ)
    (h : ∀ σ, F (reverseSpin (g.reached B U) σ) = -F σ) :
    spinAvg (fun σ => if fkAligned g B σ then F σ else 0) = 0 := by
  let L := g.reached B U
  let K := fun σ => if fkAligned g B σ then F σ else 0
  have hK : ∀ σ, K (reverseSpin L σ) = -K σ := by
    intro σ
    simp only [K, L, fkAligned_reverse, h]
    split <;> simp
  have hs := Equiv.sum_comp ((reverseSpin_involutive L).toPerm (reverseSpin L)) K
  change (∑ σ, K (reverseSpin L σ)) = ∑ σ, K σ at hs
  simp only [hK, Finset.sum_neg_distrib] at hs
  have hz : (∑ σ, K σ) = 0 := by linarith only [hs]
  exact (congrArg (fun z : ℝ => z / 2 ^ Fintype.card V) hz).trans (zero_div _)

/-- Cancellation outside a connection event bounds a spin integral by its
uniform bound times the unnormalized mass of the connection event. -/
lemma fk_flip_bound (D U W : Finset V) (F : (V → Bool) → ℝ) {c : ℝ}
    (h : ∀ σ, |F σ| ≤ c)
    (hflip : ∀ B, ¬fkConnects g U W B → ∀ σ,
      F (reverseSpin (g.reached B U) σ) = -F σ) :
    |spinAvg (fun σ => g.fieldWeight D 0 1 0 σ * F σ)| ≤
      g.Z D 0 * fkConnection g D U W * c := by
  rw [fkExpansion, fkConnection, mul_div_cancel₀ _ (g.Z_pos D).ne', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B _ => ?_)
  by_cases hc : fkConnects g U W B
  · rw [ite_eq_left hc, abs_mul, abs_of_nonneg (fkBond_nonneg g D B), fkMass, mul_assoc,
      ← spinAvg_mul_right]
    apply mul_le_mul_of_nonneg_left _ (fkBond_nonneg g D B)
    apply spinAvg_abs_le
    intro σ
    split
    · simpa using h σ
    · simp
  · rw [ite_eq_right hc, aligned_spinAvg_zero g B U F (hflip B hc)]
    simp

end UniqueCFT.Mixing

end
