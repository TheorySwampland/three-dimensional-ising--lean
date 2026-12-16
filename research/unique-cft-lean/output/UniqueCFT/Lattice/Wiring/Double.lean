module

public import UniqueCFT.Lattice.Wiring.Response
import IsingI.Harnack

/-!
# Two patches with independent radii

Estimate the second field at every point of the first buffer by its
single-patch leg. Harnack comparison on the original free graph moves this
endpoint to the first center. The rest of the domain is arbitrary.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI WireBound
open IsingI.BoxHit (density)

theorem OnBox.beyond {T : Finset Site} {o p : Site} {s t : ℕ} {k : ↥T → ℝ}
    (hk : OnBox p t k) (hfar : s + t ≤ latticeRadius (p - o)) : Beyond o s k := by
  intro i hi
  apply hk
  have hd := radius_triangle p i.val o
  rw [radius_symm p i.val] at hd
  omega

/-- Two arbitrary nonnegative patches in a free domain with disjoint
intact buffers. Neither the radii nor the wire strengths need coincide. -/
def Double (ν : CriticalState) (b : ℕ) (C : ℝ) : Prop :=
  ∀ (T : Finset Site) (o p : Site) (s t : ℕ), 0 < s → 0 < t →
    translate o (box (b * s)) ⊆ T → translate p (box (b * t)) ⊆ T →
    b * s + b * t ≤ latticeRadius (p - o) →
    ∀ h k : ↥T → ℝ, 0 ≤ h → 0 ≤ k → OnBox o s h → OnBox p t k →
      wirePair (Harnack.coupling (graph T)) h k ≤
        C / (Real.sqrt (density ν s) * Real.sqrt (density ν t)) * G T o p

theorem exists_double (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧ Double ν b C := by
  obtain ⟨a, C, ha, hC, hresp⟩ := exists_response ν
  obtain ⟨d, D, hd, hD, hsingle⟩ := exists_single ν
  obtain ⟨J, H, hJ, hH, hcomp⟩ := Harnack.exists_comparison ν
  let b := max (J * a) d
  have hJ' : 1 ≤ J := by omega
  have hb : d ≤ b := le_max_right _ _
  have hH' : 0 < H := zero_lt_one.trans_le hH
  refine ⟨b, C * D * H, hd.trans hb, by positivity, ?_⟩
  intro T o p s t hs ht ho hp hfar h k hh hk hx hy
  have hja : J * (a * s) ≤ b * s := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right s (le_max_left _ _)
  have has : a * s ≤ b * s := (Nat.le_mul_of_pos_left _ hJ').trans hja
  have hdt := Nat.mul_le_mul_right t hb
  have ht' := Nat.le_mul_of_pos_left t hd
  have hsingle' := hsingle T p t ht ((cube_mono p hdt).trans hp) k hk hy
  have hfar' : a * s + t ≤ latticeRadius (p - o) := by omega
  have hG := G_nonneg T o p
  have hden := Real.sqrt_pos.mpr (BoxHit.density_pos ν ht)
  refine (hresp T o s hs ((cube_mono o has).trans ho) h k hh hk hx
    (hy.beyond hfar') (D / Real.sqrt (density ν t) * (H * G T o p)) (by positivity)
    ?_).trans_eq ?_
  · intro i hi
    have hdist := radius_triangle p i.val o
    rw [radius_symm p i.val] at hdist
    refine (hsingle' i (by omega)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [G_symm T o p]
    exact hcomp (a * s) (Nat.mul_pos ha hs) o T ((cube_mono o hja).trans ho) p
      (by omega) i.val (mem_cube.mpr hi.le) o (center_mem o _)
  · ring

/-- The original single- and double-leg conventions, now valid at every
positive radius with a common buffer and coefficient. -/
theorem exists_all_leg (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧ ∀ r : ℕ, 0 < r →
      ∀ t : ℝ, 0 ≤ t → SingleLeg ν (mag t) r b C ∧ DoubleLeg ν (wire t) r b C := by
  obtain ⟨a, A, ha, hA, hsingle⟩ := exists_single ν
  obtain ⟨d, D, _, hD, hdouble⟩ := exists_double ν
  refine ⟨max a d, max A D, ha.trans (le_max_left _ _), by positivity, ?_⟩
  intro r hr t ht
  have har := Nat.mul_le_mul_right r (le_max_left a d)
  have hdr := Nat.mul_le_mul_right r (le_max_right a d)
  constructor
  · intro T o hT i hi hfar
    rw [mag_of_mem _ _ _ hi]
    refine (hsingle T o r hr ((cube_mono o har).trans hT) _
      (boxField_nonneg ht T o r) (onBox_boxField _ _ _ _) ⟨i, hi⟩ (har.trans hfar)).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_max_left _ _) (Real.sqrt_nonneg _)) (G_nonneg _ _ _)
  · intro T o p ho hp hfar
    have hu := hdouble T o p r r hr hr ((cube_mono o hdr).trans ho)
      ((cube_mono p hdr).trans hp) (by omega) _ _
      (boxField_nonneg ht T o r) (boxField_nonneg ht T p r)
      (onBox_boxField _ _ _ _) (onBox_boxField _ _ _ _)
    rw [← sq, Real.sq_sqrt (BoxHit.density_pos ν hr).le] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_max_right _ _) (BoxHit.density_pos ν hr).le) (G_nonneg _ _ _))

end UniqueCFT.Wiring
end
