module

public import StressTensor.IsingIII.QuarterTurn.Geometry
public import StressTensor.IsingIII.QuarterTurn.Tube.Basic
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The ordered Euclidean quarter turn lifts to a strip of complex boosts
in the absolute forward tube. Both boundary lines are included. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn.Path

open QFTInfra.Foundation
open QFTInfra.WickRotationReconstruction (wickRotate)
open StressTensor.IsingIII.OPE.Buffered
open OSReconstruction

variable {n : ℕ} {X : Config 2 n}

/-- Imaginary displacement obtained from time t by a boost with rapidity b. -/
def ray (b t : ℝ) : Point 2 := ![Real.cosh b * t, Real.sinh b * t, 0]

theorem ray_sub (b u v : ℝ) : ray b u - ray b v = ray b (u - v) := by
  funext i
  fin_cases i <;> simp [ray, mul_sub]

theorem ray_future (b : ℝ) {t : ℝ} (ht : 0 < t) : InOpenForwardCone 2 (ray b t) := by
  refine ⟨mul_pos (Real.cosh_pos _) ht, ?_⟩
  have he : MinkowskiSpace.minkowskiNormSq 2 (ray b t) =
      -(Real.cosh b ^ 2 - Real.sinh b ^ 2) * t ^ 2 := by
    change (∑ i : Fin 3, MinkowskiSpace.metricSignature 2 i * ray b t i * ray b t i) = _
    rw [Fin.sum_univ_three]
    change (-1 : ℝ) * (Real.cosh b * t) * (Real.cosh b * t) +
      1 * (Real.sinh b * t) * (Real.sinh b * t) + 1 * 0 * 0 = _
    ring
  rw [he, Real.cosh_sq_sub_sinh_sq, neg_one_mul]
  exact neg_neg_of_pos (pow_pos ht _)

/-- The first time is measured from zero. The remaining imaginary time
increments are all transformed by the very same real boost. -/
theorem forward (hX : Magnetic.Ordered X) (b : ℝ) (Z : Fin n → Fin 3 → ℂ)
    (hZ : ∀ i k, (Z i k).im = ray b (X i 0) k) : Z ∈ ForwardTube 2 n := by
  intro i
  dsimp only
  split
  · simpa only [Pi.zero_apply, sub_zero, hZ] using ray_future b (hX.1 i)
  · rename_i hi
    let j : Fin n := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩
    have hj : j < i := Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.one_pos)
    have h := ray_future b (t := X i 0 - X j 0) (sub_pos.mpr (hX.2 hj))
    rw [← ray_sub] at h
    simp only [Complex.sub_im, hZ]
    exact h

private theorem time_pos {s u α : ℝ} (hs : 0 < s) (hu : 0 < u)
    (ha : 0 ≤ α) (hb : α ≤ Real.pi / 2) :
    0 < s * Real.cos α + u * Real.sin α := by
  rcases ha.eq_or_lt with he | hα
  · subst α
    simpa using hs
  have hc : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hα.le, hb⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα (hb.trans_lt (half_lt_self Real.pi_pos))
  exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le hc) (mul_pos hu hsin)

/-- Strict ordering of the first two coordinates propagates to the
entire quarter turn, including both bounding angles. -/
theorem ordered (hX : Magnetic.Ordered X) (hx : ∀ i, 0 < X i 1)
    (hm : StrictMono (fun i => X i 1)) {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ Real.pi / 2) :
    Magnetic.Ordered (rotate α ∘ X) := by
  refine ⟨fun i => time_pos (hX.1 i) (hx i) ha hb, ?_⟩
  intro i j hij
  change X i 0 * Real.cos α + X i 1 * Real.sin α <
    X j 0 * Real.cos α + X j 1 * Real.sin α
  have hp := time_pos (sub_pos.mpr (hX.2 hij)) (sub_pos.mpr (hm hij)) ha hb
  rw [sub_mul, sub_mul] at hp
  linarith only [hp]

/-- Addition of rapidities acts by composition in the distinguished plane. -/
theorem boost_add (w z : ℂ) (p : Fin 3 → ℂ) : boost (w + z) p = boost w (boost z p) := by
  funext k
  fin_cases k <;> simp [boost, Complex.cosh_add, Complex.sinh_add] <;> ring

/-- Separate the Euclidean rotation from the remaining real boost. -/
theorem boosted_split (X : Config 2 n) (z : ℂ) (i : Fin n) :
    boosted X z i = boost (z.re : ℂ) (wickRotate (rotate z.im ∘ X) i) := by
  rw [← boosted_vertical]
  unfold boosted
  rw [← boost_add, Complex.re_add_im]

/-- At complex rapidity the imaginary component depends only on the
rotated time and the real rapidity. -/
theorem boosted_im (X : Config 2 n) (z : ℂ) (i : Fin n) (k : Fin 3) :
    (boosted X z i k).im = ray z.re (rotate z.im (X i) 0) k := by
  rw [boosted_split]
  fin_cases k <;> simp [boost, ray, wickRotate, Complex.sinh_ofReal_re]

private theorem inside_of_forward {Z : Fin n → Fin 3 → ℂ} (hZ : Z ∈ ForwardTube 2 n) :
    Tube.Inside Z := by
  unfold Tube.Inside
  rw [← forwardTube_flatten_eq_tubeDomain]
  exact ⟨Z, hZ, rfl⟩

/-- Wick rotation alone requires only positive ordered times. -/
theorem wick_inside (hX : Magnetic.Ordered X) : Tube.Inside (wickRotate X) := by
  apply inside_of_forward
  refine forward hX 0 _ ?_
  intro i k
  fin_cases k <;> simp [wickRotate, ray]

/-- Every real rapidity is allowed along the closed imaginary quarter strip. -/
theorem inside (hX : Magnetic.Ordered X) (hx : ∀ i, 0 < X i 1)
    (hm : StrictMono (fun i => X i 1)) {z : ℂ} (ha : 0 ≤ z.im) (hb : z.im ≤ Real.pi / 2) :
    Tube.Inside (boosted X z) :=
  inside_of_forward (forward (ordered hX hx hm ha hb) z.re _ (boosted_im X z))

end StressTensor.IsingIII.QuarterTurn.Path
end
