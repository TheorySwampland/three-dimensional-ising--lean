module

public import IsingI.WireBound.Basic
public import IsingI.WireBound.Absorb
import IsingI.Harnack.Cut
import NonGaussianQFT.Current.Connectivity

/-! Geometry of a shell strictly inside an intact lattice buffer. -/

@[expose] public section
noncomputable section
namespace IsingI.WireBound

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open BoxHit

variable {T : Finset Site} {o p x y : Site} {r s k L J : ℕ} {ν : CriticalState} {H c : ℝ}

theorem mem_cube : x ∈ translate o (box r) ↔ latticeRadius (x - o) ≤ r :=
  Harnack.mem_cube

theorem cube_mono (o : Site) (hrs : r ≤ s) :
    translate o (box r) ⊆ translate o (box s) :=
  fun _ hx => mem_cube.mpr ((mem_cube.mp hx).trans hrs)

theorem center_mem (o : Site) (r : ℕ) : o ∈ translate o (box r) :=
  mem_cube.mpr (by rw [sub_self, latticeRadius_eq_zero.mpr rfl]; exact Nat.zero_le _)

theorem radius_symm (x y : Site) : latticeRadius (x - y) = latticeRadius (y - x) :=
  Harnack.radius_symm x y

theorem radius_triangle (x y z : Site) :
    latticeRadius (x - z) ≤ latticeRadius (x - y) + latticeRadius (y - z) :=
  Harnack.radius_triangle x y z

theorem G_symm (T : Finset Site) (x y : Site) : G T x y = G T y x := by
  by_cases hx : x ∈ T
  · by_cases hy : y ∈ T
    · rw [G_of_mem hx hy, G_of_mem hy hx, RandomCurrent.Graph.corr, RandomCurrent.Graph.corr,
        RandomCurrent.pair_comm]
    · simp [G, hy]
  · simp [G, hx]

/-- A fixed multiple suffices both for the interior lower bound and for
Harnack comparison, irrespective of the positions of the holes outside. -/
def buffer (L J k : ℕ) : ℕ := (L + J + 2) * k

theorem room (L J : ℕ) (hs : 0 < s) (hsk : s ≤ k * r) :
    s < buffer L J k * r ∧ L * s ≤ buffer L J k * r ∧ J * s ≤ buffer L J k * r ∧
      k * r ≤ buffer L J k * r := by
  have hl := Nat.mul_le_mul_left L hsk
  have hj := Nat.mul_le_mul_left J hsk
  rw [buffer, Nat.mul_assoc, Nat.add_mul, Nat.add_mul]
  omega

theorem shell_lower (hi : InteriorLower ν L c) (hs : 0 < s)
    (hsk : s ≤ k * r) (ht : translate o (box (buffer L J k * r)) ⊆ T)
    (x y : Site) (hx : latticeRadius (x - o) = s) (hy : latticeRadius (y - o) = s) :
    c * density ν s ≤ G T x y := by
  have hd := radius_triangle y o x
  rw [radius_symm o x] at hd
  exact hi T o s hs ((cube_mono o (room L J hs hsk).2.1).trans ht)
    x (mem_cube.mpr (by omega)) y (mem_cube.mpr (by omega)) s hs (by omega)

theorem shell_upper (hh : Harnack.Comparison J H) (hs : 0 < s)
    (hsk : s ≤ k * r) (ht : translate o (box (buffer L J k * r)) ⊆ T)
    (hy : buffer L J k * r ≤ latticeRadius (y - o)) (x : Site)
    (hx : latticeRadius (x - o) = s) : G T y x ≤ H * G T o y := by
  have hj := (room L J hs hsk).2.2.1
  rw [G_symm T o y]
  exact hh s hs o T ((cube_mono o hj).trans ht) y (hj.trans hy) x
    (mem_cube.mpr hx.le) o (center_mem o s)

end IsingI.WireBound
end
