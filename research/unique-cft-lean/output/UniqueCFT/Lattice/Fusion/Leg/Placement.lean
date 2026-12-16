module

public import UniqueCFT.Lattice.Fusion.Leg.EvenShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite geometric strings of shells at widely separated scales. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Filter

/-- Distances needed for the comparison lemmas. -/
structure Placement (n m D N L : ℕ) (ε : ℝ) : Prop where
  inner_pos : 0 < n
  outer_pos : 0 < m
  gap : L ≤ D
  shrink : L*(L*n) ≤ m
  first {i : Fin N} {z : Site} : z ∈ evenShell (shellRadius n D i) →
    L * (3*n) ≤ latticeRadius z
  last {i : Fin N} {z : Site} : z ∈ evenShell (shellRadius n D i) →
    2 * (L * latticeRadius z) ≤ m
  direct : 2 * (L * (3*n)) ≤ m
  short {i : Fin N} {z : Site} : z ∈ evenShell (shellRadius n D i) →
    (latticeRadius z : ℝ) ≤ ε * m

private theorem between {n D L N : ℕ} (hD : 3*L ≤ D) (hd : 0 < D)
    {i : Fin N} {z : Site} (hz : z ∈ evenShell (shellRadius n D i)) :
    L * (3*n) ≤ latticeRadius z ∧ latticeRadius z ≤ (2*(2*D)^N)*n := by
  obtain ⟨hl,hr,_⟩ := mem_evenShell.mp hz
  have hp : 0 < 2 * D := by omega
  constructor
  · apply le_trans _ hl
    rw [← mul_assoc,mul_comm L, mul_comm, shellRadius]
    apply Nat.mul_le_mul_left
    exact (show 3*L ≤ 2*D by omega).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right hp (Nat.succ_pos i.val))
  · apply hr.trans
    rw [shellRadius,mul_comm n,← mul_assoc]
    exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp i.isLt))

theorem eventually_placement {L : ℕ} (hl : 1 ≤ L) (N : ℕ) {ε : ℝ} (hε : 0 < ε)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hr : Tendsto (fun j => (m j : ℝ) / n j) atTop atTop) :
    ∀ᶠ j in atTop, Placement (n j) (m j) (3*L) N L ε := by
  let D := 3*L
  let B := L + 3 + 2*(2*D)^N
  have hL : L ≤ B := by unfold B; omega
  have hB : 3 ≤ B := by unfold B; omega
  have hs : 2*(2*D)^N ≤ B := by unfold B; omega
  have hd : 0 < D := by unfold D; omega
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hr.eventually (eventually_ge_atTop ((2*(L*B):ℕ):ℝ)),
    hr.eventually (eventually_ge_atTop ((B:ℝ)/ε))] with j hj hj' hj''
  have hp : 0 < (n j : ℝ) := Nat.cast_pos.mpr hj
  have hscale : 2 * (L * (B * n j)) ≤ m j := by
    rw [← mul_assoc L,← mul_assoc]
    exact_mod_cast (le_div_iff₀ hp).mp hj'
  have hsmall : ((B * n j:ℕ):ℝ) ≤ ε * m j := by
    rw [Nat.cast_mul,mul_comm ε]
    exact (div_le_div_iff₀ hε hp).mp hj''
  have ht : 0 < B := by omega
  have hm := lt_of_lt_of_le (by positivity : 0 < 2*(L*(B*n j))) hscale
  have hbound {i : Fin N} {z : Site} (hz : z ∈ evenShell (shellRadius (n j) D i)) :
      latticeRadius z ≤ B * n j :=
    (between le_rfl hd hz).2.trans (Nat.mul_le_mul_right _ hs)
  refine ⟨hj,hm,by omega,?_,?_,?_,?_,?_⟩
  · exact (Nat.mul_le_mul_left L (Nat.mul_le_mul_right _ hL)).trans (by omega)
  · intro i z hz
    exact (between le_rfl hd hz).1
  · intro i z hz
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left L (hbound hz))).trans hscale
  · exact (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_left L (Nat.mul_le_mul_right _ hB))).trans hscale
  · intro i z hz
    exact (Nat.cast_le.mpr (hbound hz)).trans hsmall

end UniqueCFT.Fusion
end
