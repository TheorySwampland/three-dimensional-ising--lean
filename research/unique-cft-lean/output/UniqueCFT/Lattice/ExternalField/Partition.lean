module

public import UniqueCFT.Lattice.ExternalField.BandCost
public import UniqueCFT.Lattice.Mixing.Test
import Mathlib.Tactic.Ring

/-!
# Screening finite partition functions

The separate field tilts on the two blocks act by nonnegative linear
maps on the joint table. Their partition functions have the same
cross-ratio bound as the unperturbed two-block weights.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI.Harnack

variable {V A B : Type*} [Fintype V]

private def tilt (h : V → ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (∑ i, h i * sgn (σ i))

private theorem tilt_local {S : Finset V} {h : V → ℝ} (hs : ∀ i ∉ S, h i = 0) :
    SpinLocal S (tilt h) := by
  intro σ τ he
  apply congrArg Real.exp
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [he i hi]
  · simp [hs i hi]

/-- The perturbations may be arbitrary real fields on the two supports.
There is no symmetry, order or positivity assumption on their values. -/
theorem CrossRatioBound.partition {J : V → V → ℝ} {g : V → ℝ} {S T : Finset V} {C : ℝ}
    (h : CrossRatioBound (blockWeight J g S T) C)
    (H : A → V → ℝ) (K : B → V → ℝ)
    (hH : ∀ a i, i ∉ S → H a i = 0) (hK : ∀ b i, i ∉ T → K b i = 0) :
    CrossRatioBound (fun a b => part J (g + H a + K b)) C := by
  let f := fun a u => tilt (H a) (extendSpin S u)
  let k := fun b v => tilt (K b) (extendSpin T v)
  have h₁ := h.mapLeft f (fun _ _ => (Real.exp_pos _).le)
  have h₂ := h₁.mapRight k (fun _ _ => (Real.exp_pos _).le)
  have he (a : A) (b : B) :
      (∑ v, k b v * ∑ u, f a u * blockWeight J g S T u v) = part J (g + H a + K b) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ u, ∑ v, blockWeight J g S T u v * (f a u * k b v)
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [blockWeight_test J g S T (fun u v => f a u * k b v)]
    simp only [f, k, (tilt_local (hH a)).factor, (tilt_local (hK b)).factor]
    simp only [part, mass_field_add, tilt, mul_assoc]
  intro a a' b b'
  simpa only [he] using h₂ a a' b b'

/-- Changing the exterior field changes the free-energy increment of an
interior field by at most the log odds of the separating band. -/
theorem abs_log_part_le_bandCost (o : Site) {r R : ℕ} (hr : r < R) {D : Finset Site}
    (g h k : ↥D → ℝ) (hh : ∀ i, r < latticeRadius (i.val - o) → h i = 0)
    (hk : ∀ i, latticeRadius (i.val - o) < R → k i = 0) :
    let J := coupling (graph D)
    |(Real.log (part J (g + h)) - Real.log (part J g)) -
      (Real.log (part J (g + h + k)) - Real.log (part J (g + k)))| ≤ bandCost D o r R g := by
  have ht := crossRatioBound_across_band hr (Finset.Subset.refl (inside D o r))
    (Finset.Subset.refl (outside D o R)) (crossRatioBound_bandCost o hr g)
  let H := fun b : Bool => if b then h else 0
  let K := fun b : Bool => if b then k else 0
  have hH : ∀ b i, i ∉ inside D o r → H b i = 0 := by
    rintro (_ | _) i hi
    · rfl
    · exact hh i (lt_of_not_ge (mt mem_inside.mpr hi))
  have hK : ∀ b i, i ∉ outside D o R → K b i = 0 := by
    rintro (_ | _) i hi
    · rfl
    · exact hk i (lt_of_not_ge (mt mem_outside.mpr hi))
  have hb := (ht.partition H K hH hK).abs_log (fun _ _ => part_pos _ _)
    (Real.exp_pos _) true false false true
  simp only [H, K, Bool.false_eq_true, ↓reduceIte, add_zero, Real.log_exp] at hb
  dsimp only
  refine le_trans (le_of_eq ?_) hb
  congr 1
  ring

end UniqueCFT.Mixing
end
