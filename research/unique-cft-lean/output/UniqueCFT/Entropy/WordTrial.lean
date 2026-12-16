module

public import UniqueCFT.Entropy.WordAlgebra
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Variational tests on commuting algebras

A finite family of pairs represents a sum of products of operators.
The joint state is the vacuum vector state. The product of the two
vacuum marginals is read on the algebraic Hilbert tensor product. Only
finite sums are used in a test, so the completion is unnecessary.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B A' B' : VonNeumannAlgebra H} {Ω : H} {t : ℝ}

/-- A finite sum of products from the two algebras. -/
structure Trial (A B : VonNeumannAlgebra H) where
  n : ℕ
  left : Fin n → H →L[ℂ] H
  right : Fin n → H →L[ℂ] H
  mem_left : ∀ i, left i ∈ A
  mem_right : ∀ i, right i ∈ B

namespace Trial

def scalar (A B : VonNeumannAlgebra H) (x : ℝ) : Trial A B where
  n := 1
  left _ := (x : ℂ) • 1
  right _ := 1
  mem_left _ := A.toStarSubalgebra.smul_mem (one_mem _) _
  mem_right _ := one_mem _

instance : Nonempty (Trial A B) := ⟨scalar A B 0⟩

def joint (u : Trial A B) (Ω : H) : H := ∑ i, u.left i (u.right i Ω)

def reference (u : Trial A B) (Ω : H) : H ⊗[ℂ] H :=
  ∑ i, (star (u.left i)) Ω ⊗ₜ[ℂ] (star (u.right i)) Ω

def objective (u : Trial A B) (Ω : H) (t : ℝ) : ℝ :=
  2 * (inner ℂ Ω (u.joint Ω)).re - (t * ‖u.joint Ω‖ ^ 2 + ‖u.reference Ω‖ ^ 2)

def enlarge (u : Trial A B) (ha : A ≤ A') (hb : B ≤ B') : Trial A' B' where
  n := u.n
  left := u.left
  right := u.right
  mem_left i := ha (u.mem_left i)
  mem_right i := hb (u.mem_right i)

def swap (u : Trial A B) : Trial B A :=
  ⟨u.n, u.right, u.left, u.mem_right, u.mem_left⟩

theorem swap_joint (u : Trial A B) (hab : Apart A B) (Ω : H) :
    u.swap.joint Ω = u.joint Ω := by
  unfold joint swap
  apply Finset.sum_congr rfl
  intro i _
  have e := VonNeumannAlgebra.mem_commutant_iff.mp (hab (u.mem_left i)) _ (u.mem_right i)
  exact congrArg (fun f : H →L[ℂ] H => f Ω) e

theorem swap_reference (u : Trial A B) (Ω : H) :
    u.swap.reference Ω = TensorProduct.comm ℂ H H (u.reference Ω) := by
  simp [reference, swap, map_sum]
  rfl

theorem swap_objective (u : Trial A B) (hab : Apart A B) (Ω : H) (t : ℝ) :
    u.swap.objective Ω t = u.objective Ω t := by
  rw [objective, objective, u.swap_joint hab, u.swap_reference, TensorProduct.norm_comm]

theorem scalar_objective (A B : VonNeumannAlgebra H) (x t : ℝ) (hΩ : ‖Ω‖ = 1) :
    (scalar A B x).objective Ω t = 2*x - (t*x^2 + x^2) := by
  have he : (scalar A B x).joint Ω = (x : ℂ) • Ω := by
    unfold joint scalar
    rw [Fin.sum_univ_one]
    rfl
  have hr : (scalar A B x).reference Ω = ((x : ℂ) • Ω) ⊗ₜ[ℂ] Ω := by
    unfold reference scalar
    rw [Fin.sum_univ_one]
    simp [star_smul]
  rw [objective, he, hr, TensorProduct.norm_tmul, norm_smul, inner_smul_right,
    inner_self_eq_norm_sq_to_K]
  simp [hΩ, sq_abs]

theorem upper (u : Trial A B) (hΩ : ‖Ω‖ = 1) (ht : 0 < t) :
    u.objective Ω t ≤ 1 / t := by
  have he : (inner ℂ Ω (u.joint Ω)).re ≤ ‖u.joint Ω‖ := by
    simpa only [hΩ, one_mul] using
      (Complex.re_le_norm _).trans (norm_inner_le_norm Ω (u.joint Ω))
  have hb : 2 * ‖u.joint Ω‖ - t * ‖u.joint Ω‖ ^ 2 ≤ 1 / t := by
    rw [le_div_iff₀ ht]
    nlinarith only [sq_nonneg (1 - t * ‖u.joint Ω‖)]
  unfold objective
  linarith only [he, hb, sq_nonneg ‖u.reference Ω‖]

end Trial

/-- The mutual-information resolvent, the supremum over finite tests. -/
def resolvent (Ω : H) (A B : VonNeumannAlgebra H) (t : ℝ) : ℝ :=
  ⨆ u : Trial A B, u.objective Ω t

theorem Trial.le_resolvent (u : Trial A B) (hΩ : ‖Ω‖ = 1) (ht : 0 < t) :
    u.objective Ω t ≤ resolvent Ω A B t := by
  apply le_ciSup _ u
  exact ⟨1/t, by rintro _ ⟨v, rfl⟩; exact v.upper hΩ ht⟩

theorem resolvent_upper (hΩ : ‖Ω‖ = 1) (A B : VonNeumannAlgebra H) (ht : 0 < t) :
    resolvent Ω A B t ≤ 1 / t :=
  ciSup_le (fun u => u.upper hΩ ht)

theorem resolvent_lower (hΩ : ‖Ω‖ = 1) (A B : VonNeumannAlgebra H) (ht : 0 < t) :
    1 / (1+t) ≤ resolvent Ω A B t := by
  refine le_trans (le_of_eq ?_) ((Trial.scalar A B (1/(1+t))).le_resolvent hΩ ht)
  rw [Trial.scalar_objective _ _ _ _ hΩ]
  field_simp
  ring

theorem resolvent_mono (hΩ : ‖Ω‖ = 1) (ha : A ≤ A') (hb : B ≤ B') (ht : 0 < t) :
    resolvent Ω A B t ≤ resolvent Ω A' B' t :=
  ciSup_le (fun u => (u.enlarge ha hb).le_resolvent hΩ ht)

theorem resolvent_swap (hΩ : ‖Ω‖ = 1) (hab : Apart A B) (ht : 0 < t) :
    resolvent Ω A B t = resolvent Ω B A t := by
  have aux : ∀ {P Q : VonNeumannAlgebra H}, Apart P Q →
      resolvent Ω P Q t ≤ resolvent Ω Q P t := by
    intro P Q hp
    apply ciSup_le
    intro u
    exact (u.swap_objective hp Ω t).symm.le.trans (u.swap.le_resolvent hΩ ht)
  exact le_antisymm (aux hab) (aux hab.symm)

theorem resolvent_antitone (hΩ : ‖Ω‖ = 1) (A B : VonNeumannAlgebra H) :
    AntitoneOn (resolvent Ω A B) (Set.Ioi 0) := by
  intro s hs t _ hst
  apply ciSup_le
  intro u
  apply le_trans _ (u.le_resolvent hΩ hs)
  unfold Trial.objective
  exact sub_le_sub le_rfl (add_le_add (mul_le_mul_of_nonneg_right hst (sq_nonneg _)) le_rfl)

end UniqueCFT.Entropy.PulseWord.Algebra
end
