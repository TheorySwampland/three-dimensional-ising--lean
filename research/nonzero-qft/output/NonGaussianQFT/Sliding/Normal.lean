module

public import NonGaussianQFT.Sliding.Difference
public import NonzeroQFT.SelectionMMS

/-! A two-step second difference along a lattice mirror normal.

Two observables at comparable depths represent an off-axis displacement.
Differencing both observables extracts the required second difference.
Their squared reflection norms are controlled by the corresponding axial
correlation at the starting depth.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding

/-- A primitive lattice normal. The integer `depth` is normalized so reflection
subtracts exactly `depth` copies of the step, both for axes and for diagonals. -/
structure Normal where
  mirror : LatticeMirror
  step : Site
  depth : Site →+ ℤ
  height_pos : ∀ x, 0 < depth x → 0 < mirror.height x
  reflected : ∀ x, mirror.site x = x - depth x • step
  depth_step : depth step = 2
  unit_component : ∃ i, step i = 1

/-- Centered second difference, with the increment itself as argument. -/
def second (G : Site → ℝ) (v x : Site) : ℝ :=
  G (x - v) - G x - (G x - G (x + v))

namespace Normal

variable (d : Normal)

theorem depth_shift (x : Site) (n : ℤ) :
    d.depth (x + n • d.step) = d.depth x + 2 * n := by
  rw [map_add, map_zsmul, d.depth_step, Int.zsmul_eq_mul, mul_comm n]

theorem mirror_shift (x : Site) (n : ℤ) :
    d.mirror.site (x + n • d.step) = d.mirror.site x - n • d.step := by
  rw [d.reflected, d.depth_shift, d.reflected, add_smul, two_mul, add_smul]
  abel

/-- Single spins translated successively into the positive half-space. -/
def path (x : Site) (hx : 0 < d.depth x) (n : ℕ) : Observable d.mirror :=
  Observable.spin d.mirror (x + (n : ℤ) • d.step)
    (d.height_pos _ (by rw [d.depth_shift]; omega))

def ray (ν : CriticalState) (x y : Site) (n : ℕ) : ℝ :=
  spinCorrelation ν (y - d.mirror.site x + ((2:ℤ) * n) • d.step)

theorem pair_path (ν : CriticalState) {x y : Site}
    (hx : 0 < d.depth x) (hy : 0 < d.depth y)
    (i j n : ℕ) (he : i+j = 2*n) :
    Observable.pair ν (d.path x hx i) (d.path y hy j) = d.ray ν x y n := by
  unfold path ray
  rw [Observable.pair_spin, d.mirror_shift]
  congr 1
  have he' : (i : ℤ) + j = 2 * n := by omega
  rw [← he', add_smul]
  abel

theorem ray_self_le {ν : CriticalState} (m : SelectionMMS ν)
    {x : Site} {k : ℕ} (hx : (k : ℤ) ≤ d.depth x) (n : ℕ) :
    d.ray ν x x n ≤ axialCorrelation ν k := by
  unfold ray
  refine (m.upper _).trans (m.antitone ?_)
  obtain ⟨i, hi⟩ := d.unit_component
  rw [d.reflected, sub_sub_cancel, ← add_smul]
  refine le_trans ?_ (Finset.le_sup (f := fun j =>
    (((d.depth x + (2:ℤ) * n) • d.step) j).natAbs) (Finset.mem_univ i))
  simp only [Pi.smul_apply, Int.zsmul_eq_mul, hi, mul_one]
  omega

/-- A squared difference at depth `2k` is at most the initial correlation
divided by `k²`. This estimate also applies to diagonal mirrors. -/
theorem ray_self_difference {ν : CriticalState} (m : SelectionMMS ν)
    {x : Site} {k : ℕ} (hk : 0 < k) (hx : (k : ℤ) ≤ d.depth x) :
    (k : ℝ)^2 * dec (dec (d.ray ν x x)) (2*k) ≤ axialCorrelation ν k := by
  have hx' : 0 < d.depth x := by omega
  obtain ⟨h₂, h₄⟩ := reflected_drops (d.pair_path ν hx' hx')
  exact second_drop_bound (fun _ => ν.spinCorrelation_nonneg _)
    (d.ray_self_le m hx) h₂ h₄ k

theorem ray_difference {ν : CriticalState} (m : SelectionMMS ν)
    {x y : Site} {k : ℕ} (hk : 0 < k)
    (hx : (k : ℤ) ≤ d.depth x) (hy : (k : ℤ) ≤ d.depth y) :
    (k : ℝ)^2 * |dec (dec (d.ray ν x y)) (2*k)| ≤ axialCorrelation ν k := by
  have hx' : 0 < d.depth x := by omega
  have hy' : 0 < d.depth y := by omega
  have hp := Observable.abs_pair_le ν (diff (d.path x hx') (2*k)) (diff (d.path y hy') (2*k))
  rw [pair_diff (d.pair_path ν hx' hy') _ _ (2*k) (by omega),
    pair_diff (d.pair_path ν hx' hx') _ _ (2*k) (by omega),
    pair_diff (d.pair_path ν hy' hy') _ _ (2*k) (by omega)] at hp
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (k : ℝ)),
    d.ray_self_difference m hk hx, d.ray_self_difference m hk hy]

/-- Whenever the normal component is at least `16 k`, the centered second
difference along twice the primitive normal is controlled by `q(k)/k²`. -/
theorem second_le {ν : CriticalState} (m : SelectionMMS ν)
    {z : Site} {k : ℕ} (hk : 0 < k) (hz : 16 * (k : ℤ) ≤ d.depth z) :
    (k : ℝ)^2 * |second (spinCorrelation ν) ((2 : ℤ) • d.step) z| ≤ axialCorrelation ν k := by
  let x := (k : ℤ) • d.step
  let y := z - (5 * (k : ℤ) + 2) • d.step
  have hx : (k : ℤ) ≤ d.depth x := by
    simp only [x, map_zsmul, d.depth_step, Int.zsmul_eq_mul]
    omega
  have hy : (k : ℤ) ≤ d.depth y := by
    simp only [y, map_sub, map_zsmul, d.depth_step, Int.zsmul_eq_mul]
    omega
  have he (j : ℕ) : d.ray ν x y (2*k+j) =
      spinCorrelation ν (z + ((2:ℤ)*j-2) • d.step) := by
    unfold ray
    rw [d.reflected]
    simp only [x, y, map_zsmul, d.depth_step, Int.zsmul_eq_mul]
    congr 1
    have hs : (2:ℤ) * ((2*k+j : ℕ) : ℤ) =
        (5 * (k : ℤ) + 2) - (k : ℤ) + (2*j-2) := by omega
    rw [hs, add_smul (5 * (k : ℤ) + 2 - k) (2*(j : ℤ)-2),
      sub_smul (5 * (k : ℤ) + 2) (k : ℤ), show (k : ℤ) * 2 = k + k by omega,
      add_smul (k : ℤ) (k : ℤ)]
    abel
  have h := d.ray_difference m hk hx hy
  unfold dec at h
  rw [show 2*k+1+1 = 2*k+2 by omega, he 2, he 1, ← Nat.add_zero (2*k), he 0] at h
  norm_num [second, sub_eq_add_neg, neg_smul] at h ⊢
  exact h

end Normal

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding
end
