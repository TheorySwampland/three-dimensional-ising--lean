module

public import IsingI.Harnack.Cut
public import IsingI.BoxHit.Definition
import NonGaussianQFT.Grid.Limit

/-! A macroscopic window far away from the selected local peak. The
window has diameter at most r so the unscaled susceptibility at r is a
row bound, without a change of radius. -/

@[expose] public section
noncomputable section
namespace IsingI.Harnack

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
open IsingI.BoxHit

/-- A corner of the annulus between radii 5r and 6r. -/
def window (o : Site) (r : ℕ) : Finset Site :=
  Fintype.piFinset fun i => Finset.Icc (o i + 5 * (r : ℤ)) (o i + 6 * (r : ℤ))

variable {o x y : Site} {r : ℕ}

private theorem coord_window (hx : x ∈ window o r) (i : Fin 3) :
    o i + 5 * (r : ℤ) ≤ x i ∧ x i ≤ o i + 6 * (r : ℤ) :=
  Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)

theorem window_volume (o : Site) (r : ℕ) : (r : ℝ)^3 ≤ (window o r).card := by
  have hside (i : Fin 3) :
      (Finset.Icc (o i + 5 * (r : ℤ)) (o i + 6 * (r : ℤ))).card = r + 1 := by
    rw [Int.card_Icc]
    omega
  have hcard : (window o r).card = (r+1)^3 := by simp [window, hside]
  rw [hcard, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_succ _)) _

theorem window_radius (hx : x ∈ window o r) :
    5 * r ≤ latticeRadius (x-o) ∧ latticeRadius (x-o) ≤ 6 * r := by
  constructor
  · refine le_trans ?_ (coord_bound (x-o) 0)
    have h := coord_window hx 0
    rw [Pi.sub_apply]
    omega
  · refine Finset.sup_le fun i _ => ?_
    have h := coord_window hx i
    rw [Pi.sub_apply]
    omega

theorem window_diameter (hx : x ∈ window o r) (hy : y ∈ window o r) :
    y - x ∈ box r := by
  refine mem_box_iff_latticeRadius_le.mpr (Finset.sup_le fun i _ => ?_)
  have hx' := coord_window hx i
  have hy' := coord_window hy i
  rw [Pi.sub_apply]
  omega

theorem window_row (ν : CriticalState) (T : Finset Site) (hr : 0 < r)
    (hx : x ∈ window o r) :
    (∑ y ∈ window o r, G T x y) ≤ (r : ℝ)^3 * density ν r := by
  calc
    _ ≤ ∑ y ∈ window o r, spinCorrelation ν (y-x) :=
      Finset.sum_le_sum fun y _ => G_le_spinCorrelation ν T x y
    _ ≤ boxSusceptibility ν r := by
      rw [← Finset.sum_image (f := spinCorrelation ν) (g := fun y => y-x)
        (s := window o r) (by intro i _ j _ h; simpa using h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => ν.spinCorrelation_nonneg w)
      intro w hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      exact window_diameter hx hy
    _ = _ := by unfold density; field_simp

/-- A weighted maximum gives both the gain needed at the small scale
and a pointwise upper bound on the surface of that box. -/
theorem exists_peak (hr : 0 < r) (hx : x ∈ translate o (box r))
    (f : Site → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ (z : Site) (s : ℕ), latticeRadius (z-o) ≤ 2*r ∧ s ≤ r ∧
      (r : ℝ)^2 * f x ≤ 9 * ((max 1 s : ℕ) : ℝ)^2 * f z ∧
      ∀ i : Site, latticeRadius (i-z) = s →
        latticeRadius (i-o) ≤ 2*r ∧ f i ≤ 4 * f z := by
  let d (i : Site) := 2*r + 1 - latticeRadius (i-o)
  let U := translate o (box (2*r))
  have hx' := mem_cube.mp hx
  have hxU : x ∈ U := mem_cube.mpr (by omega)
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image U
    (fun i => (d i : ℝ)^2 * f i) ⟨x, hxU⟩
  have hz' := mem_cube.mp hz
  have hd : 0 < d z := by unfold d; omega
  let s := d z / 2
  have hs : s ≤ r := by unfold s d; omega
  refine ⟨z, s, hz', hs, ?_, ?_⟩
  · have hxd : (r : ℝ) ≤ d x := Nat.cast_le.mpr (by unfold d; omega)
    have hzd : (d z : ℝ) ≤ 3 * ((max 1 s : ℕ) : ℝ) := by
      exact_mod_cast (show d z ≤ 3 * max 1 s by unfold s; omega)
    calc
      _ ≤ (d x : ℝ)^2 * f x :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hxd 2) (hf x)
      _ ≤ (d z : ℝ)^2 * f z := hmax x hxU
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hzd 2) (hf z)).trans_eq (by ring)
  · intro i hi
    have ht := radius_triangle i z o
    have hi' : latticeRadius (i-o) ≤ 2*r := by unfold s d at hi; omega
    have hid : (d z : ℝ) ≤ 2 * (d i : ℝ) := by
      have hn : d z ≤ 2 * d i := by unfold s d at hi; unfold d; omega
      exact_mod_cast hn
    refine ⟨hi', ?_⟩
    have hdp : 0 < (d z : ℝ) := Nat.cast_pos.mpr hd
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hdp)).mp
    have hd2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hid 2) (hf i)
    linarith only [hd2, hmax i (mem_cube.mpr hi')]

end IsingI.Harnack
end
