module

public import UniqueCFT.Geometry.ArcChain

/-! Elementary separation tests for supporting disks of the repair.
All statements are in physical planar coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real Set

/-- A unit vector pointing into the central upward cone. -/
structure Up (u : Plane) : Prop where
  unit : square u = 1
  cone : |u.1| ≤ u.2
  pos : 0 < u.2

namespace Up

variable {n u v : Plane} {a t : ℝ}

theorem of_angle (ht : |t| ≤ 1 / 2) : Up (normal t) :=
  ⟨square_normal t, (UnitSlope.cap_normal ht).1, (UnitSlope.cap_normal ht).2⟩

theorem of_near (h : NearTop a u) (ha : 16 * a ≤ 1 / 4) : Up u := by
  rw [← h.chart]
  exact of_angle (h.bound.trans (by linarith))

theorem chord (hu : Up u) (hv : Up v) : |u.2 - v.2| ≤ |u.1 - v.1| :=
  UnitSlope.chord hu.cone hv.cone (add_pos hu.pos hv.pos) (hu.unit.trans hv.unit.symm)

theorem vertical (hu : Up u) (hv : Up v) (h : |u.1| ≤ |v.1|) : v.2 ≤ u.2 := by
  have he := hu.unit.trans hv.unit.symm
  unfold square dot at he
  have ht := sq_le_sq.mpr h
  rw [← sq_le_sq₀ hv.pos.le hu.pos.le]
  linarith only [he, ht]

/-- Two chords from the same point and directed to the same side
form an acute or right angle. -/
theorem chord_dot (hu : Up u) (hv : Up v) (hn : Up n)
    (h : (v.1 ≤ u.1 ∧ n.1 ≤ u.1) ∨ (u.1 ≤ v.1 ∧ u.1 ≤ n.1)) :
    dot (u - v) (n - u) ≤ 0 := by
  have hs := mul_le_mul (hn.chord hu) (hu.chord hv) (abs_nonneg _) (abs_nonneg _)
  have hi : (n.2-u.2) * (u.2-v.2) ≤ |n.1-u.1| * |u.1-v.1| := by
    rw [← abs_mul] at hs
    exact (le_abs_self _).trans hs
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h₂), abs_of_nonneg (sub_nonneg.mpr h₁)] at hi
    linarith only [hi]
  rw [abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonpos (sub_nonpos.mpr h₁)] at hi
  linarith only [hi]

end Up

theorem square_nonneg (p : Plane) : 0 ≤ square p :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem dot_le_one {u v : Plane} (hu : square u = 1) (hv : square v = 1) :
    dot u v ≤ 1 := by
  have hh := square_nonneg (u-v)
  simp only [square, dot, Prod.fst_sub, Prod.snd_sub] at *
  linarith only [hh, hu, hv]

/-- A disk and an equal-radius circular section with centers separated
by a larger multiple of the chord between the two initial normals. -/
theorem chord_clear {d r : ℝ} (hr : 0 ≤ r) (hd : r ≤ d) {n u v : Plane}
    (hn : square n = 1) (hu : square u = 1) (hv : square v = 1)
    (h : dot (u-v) (n-u) ≤ 0) : r ^ 2 ≤ square (r • n - d • (u-v)) := by
  have he : square (r • n - d • (u-v)) = r ^ 2 * square n +
      d * (d-r) * square (u-v) - 2 * r * d * dot (u-v) (n-u) +
      r * d * (square v - square u) := by
    simp only [square, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [he, hn, hu, hv, sub_self, mul_zero, add_zero, mul_one]
  have hd' := hr.trans hd
  have h₁ := mul_nonneg (mul_nonneg hd' (sub_nonneg.mpr hd)) (square_nonneg (u-v))
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*r*d by positivity) h
  linarith only [h₁, h₂]

/-- A disk is clear of the specified part of the boundary. -/
def Clear (c : Plane) (r : ℝ) (A : Set Plane) : Prop :=
  ∀ ⦃z⦄, z ∈ A → r ^ 2 ≤ square (z-c)

theorem Clear.union {c : Plane} {r : ℝ} {A B : Set Plane}
    (ha : Clear c r A) (hb : Clear c r B) : Clear c r (A ∪ B) :=
  fun _ h => h.elim (fun ha' => ha ha') (fun hb' => hb hb')

theorem square_neg (z : Plane) : square (-z) = square z := by simp [square, dot]

theorem square_sub_comm (z w : Plane) : square (z-w) = square (w-z) := by
  rw [← square_neg, neg_sub]

end UniqueCFT.Geometry
end
