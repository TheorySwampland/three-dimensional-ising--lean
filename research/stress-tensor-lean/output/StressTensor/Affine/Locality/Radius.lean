module

public import StressTensor.Affine.Locality.Action
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choice of a complete observed band. For a far patch the band
encloses the marked cell. For a nearby patch its width can be enlarged
by a factor of sixteen and the band encloses the patch. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open IsingI.Harnack (radius_triangle radius_symm)

def step (o y : Site) (X : ℝ) : ℕ :=
  max (latticeRadius (o - y)) ⌊X⌋₊ / 8192

def weight (s : ℕ) (z o : Site) (X : ℝ) : ℝ :=
  1 + X / s + (latticeRadius (o - z) : ℝ) / s

variable {o y z : Site} {s k : ℕ} {X L : ℝ}

theorem step_upper (hX : 0 ≤ X) (hL : X ≤ 16*L) (ho : (latticeRadius (o-y):ℝ) ≤ 49*L) :
    128 * (step o y X : ℝ) ≤ L := by
  have hs : 8192 * step o y X ≤ max (latticeRadius (o-y)) ⌊X⌋₊ := by unfold step; omega
  have hs' := Nat.cast_le (α := ℝ) |>.mpr hs
  push_cast at hs'
  have hm := max_le ho ((Nat.floor_le hX).trans (show X ≤ 49*L by linarith))
  linarith

theorem step_near (hk : k = step o y X)
    (ho : latticeRadius (o-y) ≤ 16*k) (hX : 0 ≤ X) : 8192*(k:ℝ) ≤ X := by
  have hs : 8192*k ≤ ⌊X⌋₊ := by unfold step at hk; omega
  exact le_trans (by exact_mod_cast hs) (Nat.floor_le hX)

theorem step_far (hk : k = step o y X) (hX : 0 ≤ X) (hL : (L:ℝ) < 8*k)
    (hXL : X ≤ 16*L) (hs : (s:ℝ) ≤ L) :
    16*L + s < (latticeRadius (o-y):ℝ) := by
  have hle : (⌊X⌋₊ : ℝ) < 128*k := (Nat.floor_le hX).trans_lt (by linarith)
  have hi : ⌊X⌋₊ < 128*k := by exact_mod_cast hle
  have ht : 8192*k ≤ latticeRadius (o-y) := by unfold step at hk; omega
  have ht' : 8192*(k:ℝ) ≤ latticeRadius (o-y) := by exact_mod_cast ht
  linarith

theorem weight_pos (s : ℕ) (z o : Site) (hX : 0 ≤ X) : 0 < weight s z o X := by
  unfold weight
  positivity

theorem radius_le (hz : (latticeRadius (z-y):ℝ) ≤ X)
    (hs : 0 < s) (hk : k = step o y X) (t : ℕ) (hst : s ≤ t) (hkt : k < 2*t) :
    weight s z o X ≤ 50000 * ((t:ℝ)/s) := by
  have hu : max (latticeRadius (o-y)) ⌊X⌋₊ < 16384*t := by unfold step at hk; omega
  have hx : X ≤ 16384 * (t:ℝ) := by
    have ht : ⌊X⌋₊ + 1 ≤ 16384*t := by omega
    have ht' : (⌊X⌋₊:ℝ)+1 ≤ 16384*(t:ℝ) := by exact_mod_cast ht
    exact (Nat.lt_floor_add_one X).le.trans ht'
  have hr : (latticeRadius (o-y):ℝ) ≤ 16384*t := by
    exact_mod_cast (show latticeRadius (o-y) ≤ 16384*t by omega)
  have he := radius_triangle o y z
  rw [radius_symm y z] at he
  have he' := Nat.cast_le (α := ℝ) |>.mpr he
  rw [Nat.cast_add] at he'
  unfold weight
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hs), add_mul, add_mul, one_mul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hs.ne'), div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hs.ne')]
  linarith only [he', hz, hx, hr, Nat.cast_le (α := ℝ) |>.mpr hst, Nat.cast_nonneg (α := ℝ) t]

theorem short_weight (hz : (latticeRadius (z-y):ℝ) ≤ X)
    (hs : 0 < s) (hk : k = step o y X) (h : k < 2*s) :
    weight s z o X ≤ 50000 := by
  simpa only [div_self (Nat.cast_ne_zero.mpr hs.ne' : (s:ℝ) ≠ 0), mul_one] using
    radius_le hz hs hk s le_rfl h

theorem long_weight (hz : (latticeRadius (z-y):ℝ) ≤ X)
    (hs : 0 < s) (hk : k = step o y X) (h : 2*s ≤ k) :
    weight s z o X ≤ 50000 * ((k:ℝ)/s) :=
  radius_le hz hs hk k (by omega) (by omega)

end StressTensor.Affine.Locality
end
