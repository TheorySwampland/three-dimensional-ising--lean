module

public import UniqueCFT.Lattice.Report.Collar.Patch
public import UniqueCFT.Lattice.Report.Seam.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Once the 98 inner cubes are fixed, the open seams of the separating
surface contribute at most a positive power of the retreat distance.
Inner and outer likelihoods are arbitrary nonnegative local functions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : CriticalState) {A B P S T : Finset Site}
    {X Y G F H : SpinConfiguration → ℝ} {ε : ℝ}

open IsingI.Harnack (radius_triangle radius_symm)
open UniqueCFT.Transfer (shell mem_shell shell_boundary)

variable {a s r : ℝ} {D : ℕ} {p : SpinConfiguration → ℝ}

lemma seam_distance (ha : 0 < a) (hd : a * (D : ℝ) = 1)
    (hs : ∀ i ∈ S, 2 * latticeRadius i ≤ 3*D)
    (ht : ∀ i ∈ T, 5*D ≤ 2 * latticeRadius i)
    (x : Site) (hx : x ∈ shell 0 (2*D)) (j : Site) (hj : j ∈ S ∪ T) :
    1/2 ≤ a * (latticeRadius (j-x) : ℝ) := by
  rw [mem_shell, sub_zero] at hx
  have hh : D ≤ 2 * latticeRadius (j-x) := by
    rcases Finset.mem_union.mp hj with h | h
    · have h₁ := hs _ h
      have h₂ := radius_triangle x j 0
      rw [sub_zero, sub_zero, radius_symm x j] at h₂
      omega
    have h₁ := ht _ h
    have h₂ := radius_triangle j x 0
    rw [sub_zero, sub_zero] at h₂
    omega
  have hw := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hh) ha.le
  rw [Nat.cast_mul, Nat.cast_ofNat] at hw
  linarith only [hd, hw]

def seamCost (u : Narrow.Power) (s : ℝ) := u.cost 11250 (1/2) * s ^ (u.α - 1/2)

theorem seam_estimate (u : Narrow.Power) (ha : 0 < a) (hd : a * (D : ℝ) = 1)
    (has : a ≤ s) (hs : s ≤ 1) (hsmall : 3 * (u.b : ℝ) * s ≤ 1/2)
    (hr : 0 < r) (hr' : 1/2 - 3*s ≤ r) (w : Pattern A)
    (hpin : ∀ z : Site, latticeRadius z = 2 →
      Grid.translate (D • z) (Annulus.core r a) ⊆ A)
    (hi : ∀ i ∈ S, 2 * latticeRadius i ≤ 3*D)
    (hj : ∀ i ∈ T, 5*D ≤ 2 * latticeRadius i)
    (lp : SpinLocal S p) (lf : SpinLocal S F) (lx : SpinLocal T X) (ly : SpinLocal T Y)
    (hp : ∀ σ, 0 ≤ p σ) (hf : ∀ σ, |F σ| ≤ 1)
    (hx : ∀ σ, 0 ≤ X σ) (hy : ∀ σ, 0 ≤ Y σ)
    (hx' : 0 < ∫ σ in cylinder w, p σ * X σ ∂ν.val.toMeasure)
    (hy' : 0 < ∫ σ in cylinder w, p σ * Y σ ∂ν.val.toMeasure) :
    |givenPins ν w (fun σ => p σ * X σ) F - givenPins ν w (fun σ => p σ * Y σ) F| ≤
      2 * seamCost u s := by
  have hs' := ha.trans_le has
  have h₀ : 0 < D := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hd
  obtain ⟨m, L, hm, hl, hc, hw⟩ := Seam.cover ha hd hs' hs hr hr' hpin
  have hcut := cover_boundary (shell_boundary 0 (2 * D)) hc
  have hsep : Entropy.Transfer.Separates ν.val S (A ∪ (Finset.range m).biUnion L) T := by
    apply hcut.separates ν
    · intro i h
      change latticeRadius (i-0) < 2*D
      rw [sub_zero]
      have := hi i h
      omega
    intro i h
    change ¬ latticeRadius (i-0) < 2*D
    rw [sub_zero]
    have := hj i h
    omega
  have hd' : (0 : ℝ) < 1/2 := by norm_num
  have hcost : 0 < seamCost u s := mul_pos
    (u.cost_pos (by norm_num) hd') (Real.rpow_pos_of_pos hs' _)
  have hp' := u.hC
  refine compare_cut ν w hsep lp lf lx ly hp hf hx hy hx' hy'
    (e := fun _ => u.C * (3 * s / (1/2)) ^ u.α) (fun _ _ => by positivity) ?_
    hcost (patch_cost u hs' hd' hsmall hm)
  intro i h
  exact patch_odds u ha has hd' hsmall (hw i h) (fun x hx =>
    seam_distance ha hd hi hj x (Finset.mem_sdiff.mp (hl i h hx)).1)

end UniqueCFT.Report.Collar
end
