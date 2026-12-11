module

public import NonGaussianQFT.Annulus.MovePin
import NonGaussianQFT.Sliding.Difference

/-! Moving the far endpoint of a marked trial. MMS bounds all three
correlations in the reflected squared difference by axial correlations
in a short interval. Convexity bounds their variation on this interval. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Sliding

/-- The first forward drop controls all subsequent drops of a convex sequence. -/
private theorem right_drop {a : ℕ → ℝ} (h : Antitone (dec a)) (m k : ℕ) :
    a m - a (m + k) ≤ (k : ℝ) * dec a m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd := h (Nat.le_add_right m k)
    rw [← Nat.add_assoc, Nat.cast_succ]
    change a (m + k) - a (m + k + 1) ≤ dec a m at hd
    linarith only [ih, hd]

/-- The interval contains both displaced axial heights and the maximum
possible ℓ¹ separation of the two different sites. -/
private theorem axial_variation (ν : CriticalState) {s n r : ℕ}
    (hs : 0 < s) (hn : s ≤ 4 * n) (hr : 64 * r ≤ s) :
    axialCorrelation ν (2*n - 2*r) - axialCorrelation ν (2*n + 3*r) ≤
      40 * ((r : ℝ) / s) * axialCorrelation ν n := by
  let a := axialCorrelation ν
  have hc : Antitone (dec a) := by
    apply dec_antitone
    intro m
    simp only [dec, a]
    linarith only [ν.axial_convex m]
  let k := n - 2*r
  have hsk : (s : ℝ) ≤ 8 * k := by exact_mod_cast (show s ≤ 8*k by omega)
  have hd : 0 ≤ dec a (n+k) := sub_nonneg.mpr (ν.axial_antitone (Nat.le_succ _))
  have hstep : (s : ℝ) * dec a (n+k) ≤ 8 * a n := by
    calc
      _ ≤ 8 * k * dec a (n+k) := mul_le_mul_of_nonneg_right hsk hd
      _ ≤ 8 * a n := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((interval_drop hc n k).trans
          (sub_le_self _ (ν.spinCorrelation_nonneg _))) (by norm_num)
  rw [show 2*n - 2*r = n+k by omega, show 2*n + 3*r = n+k + 5*r by omega]
  refine (right_drop hc (n+k) (5*r)).trans ?_
  push_cast
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hs)
  calc
    _ = 5 * (r : ℝ) * (s * dec a (n+k)) := by ring
    _ ≤ 5 * (r : ℝ) * (8 * a n) := mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = _ := by
      change _ = (s : ℝ) * (40 * ((r : ℝ) / s) * a n)
      field_simp
      ring

private theorem coordinate_le (z : Site) (j : Fin 3) : (z j).natAbs ≤ latticeRadius z :=
  Finset.le_sup (f := fun k => (z k).natAbs) (Finset.mem_univ _)

/-- The displacement costs at most three times its radius in ℓ¹ distance. -/
private theorem sum_height_le (i : Fin 3) (x z : Site) :
    ∑ j, ((reflectSite i x - (x - reflectSite i z)) j).natAbs ≤
      2 * (x i).natAbs + 3 * latticeRadius z := by
  calc
    _ ≤ ∑ j : Fin 3, ((if j = i then 2 * (x i).natAbs else 0) + latticeRadius z) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := coordinate_le z j
      by_cases h : j = i
      · subst j
        simp only [Pi.sub_apply, reflectSite_apply, Function.update_self, ↓reduceIte]
        omega
      · simp [reflectSite_apply, h, hj]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Bound the squared difference in the reflection pairing, with the
diagonal covariance at the original point as the reference. -/
private theorem difference_le (ν : CriticalState) {s : ℕ} (hs : 0 < s) (i : Fin 3)
    (x : Site) (hx : (s : ℤ) ≤ 4 * x i) (z : Site) (hz : 64 * latticeRadius z ≤ s) :
    pin ν i (x - reflectSite i z) + pin ν i x -
        2 * spinCorrelation ν (reflectSite i x - (x - reflectSite i z)) ≤
      80 * ((latticeRadius z : ℝ) / s) * axialCorrelation ν (x i).natAbs := by
  let n := (x i).natAbs
  let r := latticeRadius z
  have h₁ : pin ν i (x - reflectSite i z) ≤ axialCorrelation ν (2*n - 2*r) := by
    rw [pin_eq_axial]
    apply ν.axial_antitone
    have hi := coordinate_le z i
    simp only [Pi.sub_apply, reflectSite_apply, Function.update_self]
    omega
  have h₂ : pin ν i x ≤ axialCorrelation ν (2*n - 2*r) := by
    rw [pin_eq_axial]
    exact ν.axial_antitone (Nat.sub_le _ _)
  have h₃ : axialCorrelation ν (2*n + 3*r) ≤
      spinCorrelation ν (reflectSite i x - (x - reflectSite i z)) :=
    (ν.axial_antitone (sum_height_le i x z)).trans (ν.axial_le_spinCorrelation _)
  have h₄ := axial_variation ν hs (n := n) (by omega) hz
  dsimp only [n, r] at h₁ h₂ h₃ h₄
  linarith only [h₁, h₂, h₃, h₄]

/-- A small displacement of the unmarked endpoint has a square-root
cost. The possible contacts with marked sites contribute their pin weights. -/
theorem exists_survivalLimit_move (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ (i : Fin 3) (x : Site), (s : ℤ) ≤ 4 * x i →
      ∀ z : Site, 64 * latticeRadius z ≤ s → ∀ W : Finset Site, (∀ w ∈ W, (s : ℤ) ≤ 8 * w i) →
        |Grid.survivalLimit W x (reflectSite i x - z) - Grid.survivalLimit W x (reflectSite i x)| ≤
          C * pin ν i x * (Real.sqrt ((latticeRadius z : ℝ) / s) + ∑ w ∈ W, pin ν i w) := by
  obtain ⟨K, hK, hratio⟩ := exists_axial_factor ν
  let C := Real.sqrt (80 * K) + 4 * K
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro s hs i x hx z hz W hW
  let y := x - reflectSite i z
  have hi := coordinate_le z i
  have hy : y i = x i - -(z i) := by simp [y, reflectSite_apply]
  have he : reflectSite i y = reflectSite i x - z := by
    unfold y
    rw [Lattice.reflectSite_sub, Lattice.reflectSite_invol]
  have hm := Grid.survivalLimit_move ν h i (W := W) (x := x) (y := y) (z := x)
    (fun w hw => by have := hW w hw; omega) (by omega) (by omega) (by omega)
  rw [← he]
  refine hm.trans ?_
  let P := pin ν i x
  let R := (latticeRadius z : ℝ) / s
  let Q := ∑ w ∈ W, pin ν i w
  have hP : 0 < P := pin_pos ν i x
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun w _ => (pin_pos ν i w).le
  have hR : 0 ≤ R := by unfold R; positivity
  have hax : axialCorrelation ν (x i).natAbs ≤ K * P := by
    unfold P
    rw [pin_eq_axial]
    exact hratio _ _ (by omega) (by omega)
  have hsqrt : Real.sqrt (P * (pin ν i y + P - 2 * spinCorrelation ν (reflectSite i x - y))) ≤
      C * P * Real.sqrt R := by
    have hC : Real.sqrt (80 * K) ≤ C := le_add_of_nonneg_right (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hP.le)
      (Real.sqrt_nonneg R))
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hR]
    calc
      _ ≤ P * (80 * R * axialCorrelation ν (x i).natAbs) :=
        mul_le_mul_of_nonneg_left (difference_le ν hs i x hx z hz) hP.le
      _ ≤ P * (80 * R * (K * P)) := by gcongr
      _ = _ := by ring
  have hcross : spinCorrelation ν (reflectSite i y - x) ≤ axialCorrelation ν (x i).natAbs := by
    refine (ν.spinCorrelation_le_axial _ i).trans (ν.axial_antitone ?_)
    simp only [Pi.sub_apply, reflectSite_apply, Function.update_self]
    omega
  have hpin : P ≤ axialCorrelation ν (x i).natAbs := by
    unfold P
    rw [pin_eq_axial]
    exact ν.axial_antitone (by omega)
  have hsum : (spinCorrelation ν (reflectSite i y - x) + P) * (2 * Q) ≤ C * P * Q := by
    have hC : 4 * K ≤ C := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    calc
      _ ≤ (K * P + K * P) * (2 * Q) := mul_le_mul_of_nonneg_right
        (add_le_add (hcross.trans hax) (hpin.trans hax)) (by positivity)
      _ = 4 * K * P * Q := by ring
      _ ≤ _ := by gcongr
  rw [mul_add]
  exact add_le_add hsqrt hsum

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
