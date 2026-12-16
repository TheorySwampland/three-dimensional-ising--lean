module

public import UniqueCFT.Geometry.ArcClear

/-! Distances to supporting circle centers and parametrizations of
positive and negative arcs in the horizontal order of their normals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real Set

variable {z c d n m : Plane} {r s T : ℝ}

theorem dist_sq (z c : Plane) : dist (asComplex z) (asComplex c) ^ 2 = square (z-c) := by
  rw [dist_eq_norm, Complex.sq_norm]
  rfl

theorem away (hr : 0 ≤ r) (h : r ^ 2 ≤ square (z-c)) :
    r ≤ dist (asComplex z) (asComplex c) :=
  (sq_le_sq₀ hr dist_nonneg).mp (by rwa [dist_sq])

theorem separated (hr : 0 ≤ r) (hs : 0 ≤ s) (hc : (r + s) ^ 2 ≤ square (c-d))
    (hz : square (z-c) = r ^ 2) : s ^ 2 ≤ square (z-d) := by
  have ht := dist_triangle (asComplex c) (asComplex z) (asComplex d)
  have he := away (add_nonneg hr hs) hc
  have hh : dist (asComplex c) (asComplex z) = r := by
    rw [dist_comm, ← sq_eq_sq₀ dist_nonneg hr, dist_sq, hz]
  rw [← dist_sq, sq_le_sq₀ hs dist_nonneg]
  linarith only [ht, he, hh]

theorem radial_clear (hT : 0 ≤ T) (hn : square n = 1) (hm : square m = 1)
    (h : dot c n ≤ dot c m) (hc : r ^ 2 ≤ square (T • m - c)) :
    r ^ 2 ≤ square (T • n - c) := by
  have he (u : Plane) : square (T • u - c) = T ^ 2 * square u - 2 * T * dot c u + square c := by
    simp only [square, dot, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  rw [he, hm] at hc
  rw [he, hn]
  exact hc.trans (add_le_add_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left h (mul_nonneg two_pos.le hT)) _) _)

theorem radial_distance (c : Plane) {u : Plane} (hu : square u = 1) (s : ℝ) :
    square (c + s • u - c) = s ^ 2 := by
  rw [add_sub_cancel_left, square_smul, hu, mul_one]

namespace ArcTrace

variable {g : CapGraph} {p u v : Plane} {a : ℝ}

theorem point (h : ArcTrace g p u v s) (hu : NearTop a u) (hv : NearTop a v)
    (ha : 16 * a ≤ 1 / 4) (hz : z ∈ arcSection p u v s) :
    ∃ m, Up m ∧ 0 ≤ s * (m.1 - u.1) ∧ 0 ≤ s * (v.1 - m.1) ∧
      z = (p - s • u) + s • m := by
  have hb := h.graph.bounds hz
  obtain ⟨t, ht, rfl⟩ := hz
  let n := normal (arcAngle u v t)
  have hn : Up n := Up.of_angle ((hu.intermediate hv ht).trans (by linarith))
  have h₁ : p.1 ≤ p.1 + s * (n.1 - u.1) := hb.1
  have h₂ : p.1 + s * (n.1 - u.1) ≤ p.1 + s * (v.1 - u.1) := hb.2
  refine ⟨n, hn, by linarith only [h₁], by linarith only [h₂], ?_⟩
  rw [arcPath, circleArc, arcEnd, smul_sub]
  change p + (s • n - s • u) = _
  abel

theorem positive (h : ArcTrace g p u v r) (hr : 0 < r) (hu : NearTop a u)
    (hv : NearTop a v) (ha : 16 * a ≤ 1 / 4) (hz : z ∈ arcSection p u v r) :
    ∃ m, Up m ∧ u.1 ≤ m.1 ∧ m.1 ≤ v.1 ∧ z = (p - r • u) + r • m := by
  obtain ⟨m, hm, h₁, h₂, he⟩ := h.point hu hv ha hz
  exact ⟨m, hm, sub_nonneg.mp (nonneg_of_mul_nonneg_right h₁ hr),
    sub_nonneg.mp (nonneg_of_mul_nonneg_right h₂ hr), he⟩

theorem negative (h : ArcTrace g p u v (-r)) (hr : 0 < r) (hu : NearTop a u)
    (hv : NearTop a v) (ha : 16 * a ≤ 1 / 4) (hz : z ∈ arcSection p u v (-r)) :
    ∃ m, Up m ∧ v.1 ≤ m.1 ∧ m.1 ≤ u.1 ∧ z = (p - (-r) • u) - r • m := by
  obtain ⟨m, hm, h₁, h₂, he⟩ := h.point hu hv ha hz
  rw [neg_mul, neg_nonneg] at h₁ h₂
  refine ⟨m, hm, sub_nonpos.mp (nonpos_of_mul_nonpos_right h₂ hr),
    sub_nonpos.mp (nonpos_of_mul_nonpos_right h₁ hr), ?_⟩
  rw [he, neg_smul r m, sub_eq_add_neg _ (r • m)]

end ArcTrace
end UniqueCFT.Geometry
end
