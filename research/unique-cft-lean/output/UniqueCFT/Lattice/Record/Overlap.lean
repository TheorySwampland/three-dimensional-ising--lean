module

public import UniqueCFT.Lattice.Record.Reading
public import UniqueCFT.Entropy.Record.Overlap
import UniqueCFT.Lattice.ExternalField.PinnedLower

/-!
# Quantitative overlap at a single shell

With the middle pattern fixed, compare the shell and the two endpoints
in both directions. After dividing by the square root of the complete
plane weight, all vectors with a given strip pattern are comparable to
one common positive vector.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing Entropy Entropy.Mutual
open scoped Classical

private theorem comparable_of_mass {U : Type*} {P Q a : U → ℝ} {d q p C : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (hP : ∀ u, 0 < P u)
    (he : ∀ u, Q u / Real.sqrt (P u) = d * a u)
    (hl : ∀ u, q * P u ≤ C * Q u * p)
    (hu : ∀ u, Q u * p ≤ C * q * P u) :
    ComparableVector C a (fun u => Real.sqrt (P u)) := by
  refine ⟨p * d / q, div_pos (mul_pos hp hd) hq, fun u => ?_⟩
  have hs := Real.sqrt_pos.mpr (hP u)
  have eq := (div_eq_iff hs.ne').mp (he u)
  constructor
  · rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hq]
    apply le_of_mul_le_mul_right _ hs
    calc
      _ = q * P u := by rw [mul_right_comm, ← sq, Real.sq_sqrt (hP u).le, mul_comm]
      _ ≤ C * Q u * p := hl u
      _ = _ := by rw [eq]; ring
  · rw [div_mul_eq_mul_div, div_le_iff₀ hq]
    apply le_of_mul_le_mul_right _ hs
    calc
      _ = Q u * p := by rw [eq]; ring
      _ ≤ C * q * P u := hu u
      _ = _ := by nth_rw 1 [← Real.sq_sqrt (hP u).le]; ring

theorem restrictPattern_surjective {A : Type*} {S T : Finset A} (h : S ⊆ T) :
    Function.Surjective (restrictPattern h) := by
  intro a
  refine ⟨fun i => if hi : i.val ∈ S then a ⟨i.val, hi⟩ else false, ?_⟩
  funext i
  simp only [restrictPattern, dite_eq_left i.prop]

variable {n : ℕ} {k U S M E : Finset PlaneSite} {Z : Finset ↥(box n)} {C : ℝ}

namespace Layout

variable (L : Layout n k U S M) (p : Pattern k)

theorem shell_lower (h : BackgroundBound Z L.ends C) (m : Pattern M)
    (z : Pattern Z) (u : Pattern U) (s : Pattern S) :
    recordMass L.pins p (m,z) * planePinnedTable L.pins p u s m ≤
      C * shellMass L.pins p m z u s * boxProb L.pins p (planeEvent n m) := by
  rw [← boxProb_shell, recordMass, ← boxProb_endpoints]
  simp only [boxProb_pinned]
  rw [planeEvent_eq L.middle_sub m]
  exact pinnedProb_mul_pattern_le (boxJ n) 0 Z L.ends (planeBlock L.pins)
    (planeBlockPattern L.pins p) (planeBlock L.middle_sub) (planeBlockPattern L.middle_sub m)
    (patternEvent_local Z z) (L.endpoints_local u s) h.1 h.2

/-- Single-side factorization, leaving the other end as a measured pattern. -/
abbrev LeftFactors (he : E ⊆ M) (Z : Finset ↥(box n)) :=
  ShellFactors (fun i : Pattern M × Pattern Z => (restrictPattern he i.1, i.2)) id
    (fun i => shellAmplitude L.pins p i.1 i.2 (U := U) (V := S))

theorem leftFactors {B : Screen M E Z Z} (hZ : Z ⊆ upper n) (A : ShellCut L B) :
    Nonempty (L.LeftFactors p B.strip Z) := by
  apply exists_one_sided_factors
  · exact fun _ u s => L.shellAmplitude_pos p _ hZ _ u s
  · exact fun _ _ h => A.amplitude_switch hZ h p

theorem left_comparable {he : E ⊆ M} (F : L.LeftFactors p he Z)
    (hZ : Z ⊆ upper n) (h : BackgroundBound Z L.ends C)
    (m : Pattern M) (z : Pattern Z) (s : Pattern S) :
    ComparableVector C (F.left (restrictPattern he m, z))
      (fun u => Real.sqrt (planePinnedTable L.pins p u s m)) := by
  refine comparable_of_mass (L.middle_pos p m) (L.recordMass_pos p hZ (m,z))
    (mul_pos (F.coeff_pos (m,z)) (F.right_pos (m,z) s)) (fun u => L.table_pos p u s m)
    ?_ (fun u => L.shell_lower p h m z u s) (fun u => L.shell_bound p h m z u s)
  intro u
  exact (F.factor (m,z) u s).trans (by simp only [id_eq]; ring)

theorem left_overlap {he : E ⊆ M} (F : L.LeftFactors p he Z)
    (hZ : Z ⊆ upper n) (h : BackgroundBound Z L.ends C)
    (i : Pattern E × Pattern Z × Pattern Z) :
    1 ≤ C ^ 2 * (F.firstVector i ⬝ᵥ F.secondVector i) := by
  rcases i with ⟨e,z,z'⟩
  obtain ⟨m, rfl⟩ := restrictPattern_surjective he e
  let s : Pattern S := fun _ => true
  exact (L.left_comparable p F hZ h m z s).overlap (L.left_comparable p F hZ h m z' s)
    (zero_le_one.trans h.1) (fun _ => (F.left_pos _ _).le) (fun _ => (F.left_pos _ _).le)
    (F.left_unit _) (F.left_unit _)

end Layout
end UniqueCFT.Record
end
