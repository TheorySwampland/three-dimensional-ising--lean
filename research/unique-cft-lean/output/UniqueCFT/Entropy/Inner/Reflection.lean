module

public import UniqueCFT.Entropy.Inner.Identification
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FinCases

/-! Reflection across the horizontal axis. Equating the two halves
of a cap requires a symmetry of the lattice entropy, which was not
needed for the one-sided probe estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real
open scoped ComplexConjugate

/-- Reflection of the square lattice across its first coordinate axis. -/
def horizontalFlip : Site ≃ Site where
  toFun x := ![x 0, -x 1]
  invFun x := ![x 0, -x 1]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

/-- Entropy is unchanged by reflection in the horizontal axis. -/
def FlipInvariant (S : Finset Site → ℝ) :=
  ∀ A, S (A.map horizontalFlip.toEmbedding) = S A

variable {S : Finset Site → ℝ} {r v θ : ℝ}

theorem horizontalFlip_zero : horizontalFlip 0 = 0 := by
  funext i
  fin_cases i <;> simp [horizontalFlip]

theorem embed_horizontalFlip (i : Site) : embed (horizontalFlip i) = conj (embed i) := by
  apply Complex.ext <;> simp [horizontalFlip]

theorem reflected_position (a : Circle) (z : ℂ) (i : Site) :
    position (rootSample a⁻¹ (conj z)) (horizontalFlip i) =
      conj (position (rootSample a z) i) := by
  simp only [position_rootSample, rotation_apply, embed_horizontalFlip,
    Circle.coe_inv_eq_conj, map_add, map_mul]

theorem mem_tube_conj (z : ℂ) (r a b : ℝ) : conj z ∈ tube r a b ↔ z ∈ tube r a b := by
  simp only [mem_tube, Complex.conj_im, Complex.conj_re, abs_neg, chord, neg_sq]

theorem reflected_tube (a : Circle) (z : ℂ) (r u v : ℝ) :
    sites (rootSample a⁻¹ (conj z)) (tube r u v) =
      (sites (rootSample a z) (tube r u v)).map horizontalFlip.toEmbedding := by
  ext j
  obtain ⟨i,rfl⟩ := horizontalFlip.surjective j
  rw [mem_sites (window_tube _ _ _).bounded, reflected_position, mem_tube_conj,
    Finset.mem_map]
  simp only [Equiv.toEmbedding_apply, horizontalFlip.injective.eq_iff,
    exists_eq_right, mem_sites (window_tube _ _ _).bounded]

theorem FlipInvariant.increment (hs : FlipInvariant S) (A : Finset Site) :
    Entropy.increment S 0 (A.map horizontalFlip.toEmbedding) = Entropy.increment S 0 A := by
  have he : (insert 0 A).map horizontalFlip.toEmbedding = insert 0 (A.map horizontalFlip.toEmbedding) :=
    by rw [Finset.map_insert, Equiv.toEmbedding_apply, horizontalFlip_zero]
  rw [Entropy.increment, Entropy.increment, ← he, hs, hs]

theorem frontDensity_conj (hs : FlipInvariant S) (r : ℝ) (z : ℂ) :
    frontDensity S r (conj z) = frontDensity S r z := by
  rw [frontDensity, frontDensity, ← integral_inv_eq_self _ orientation]
  have ht : capTime r (conj z) = capTime r z := by
    simp only [capTime, Complex.conj_im, Complex.conj_re, chord, neg_sq]
  exact integral_congr_ae (.of_forall fun a => by simp only [ht, reflected_tube, hs.increment])

theorem capDrop_reflect (hs : FlipInvariant S) (r v θ : ℝ) :
    capDrop S r v (π-θ) = capDrop S r v θ := by
  have he : capPoint r (v*r) (π-θ) = conj (capPoint r (v*r) θ) := by
    apply Complex.ext <;> simp [capPoint, sin_pi_sub, cos_pi_sub]
  rw [capDrop, he, frontDensity_conj hs, capDrop]

theorem capCharge_reflect (hs : FlipInvariant S) (r v θ : ℝ) :
    capCharge S r v (π-θ) = capCharge S r v θ := by
  rw [capCharge, sin_pi_sub, capDrop_reflect hs, capCharge]

theorem fullCharge_reflect (hs : FlipInvariant S) (r θ : ℝ) :
    fullCharge S r (π-θ) = fullCharge S r θ := by
  simp only [fullCharge, capCharge_reflect hs]

end UniqueCFT.Entropy.Sweep.Inner
end
