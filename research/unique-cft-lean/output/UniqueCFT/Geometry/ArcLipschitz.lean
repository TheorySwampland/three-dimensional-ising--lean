module

public import UniqueCFT.Geometry.ArcPatch
public import UniqueCFT.Geometry.ArcLever
import Mathlib.Tactic.Choose

/-! Constructing a common Lipschitz chart for the patch and the
unmodified disk. The slope bound is preserved by adjacent gluing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real Set

/-- The horizontal coordinate controls vertical increments. -/
def UnitSlope (s : Set Plane) : Prop :=
  ∀ ⦃p⦄, p ∈ s → ∀ ⦃q⦄, q ∈ s → |p.2 - q.2| ≤ |p.1 - q.1|

namespace UnitSlope

variable {s t : Set Plane} {p q r : Plane}

theorem cross (hp : p.1 ≤ q.1) (hr : q.1 ≤ r.1)
    (hpq : |p.2 - q.2| ≤ |p.1 - q.1|) (hqr : |q.2 - r.2| ≤ |q.1 - r.1|) :
    |p.2 - r.2| ≤ |p.1 - r.1| := by
  apply (abs_sub_le _ q.2 _).trans
  apply (add_le_add hpq hqr).trans
  rw [abs_of_nonpos (sub_nonpos.mpr hp), abs_of_nonpos (sub_nonpos.mpr hr),
    abs_of_nonpos (sub_nonpos.mpr (hp.trans hr))]
  linarith

theorem join (hs : UnitSlope s) (ht : UnitSlope t) (h : GraphSpan s p q)
    (h' : GraphSpan t q r) : UnitSlope (s ∪ t) := by
  have ha {x y : Plane} (hx : x ∈ s) (hy : y ∈ t) : |x.2 - y.2| ≤ |x.1 - y.1| :=
    cross (h.bounds hx).2 (h'.bounds hy).1 (hs hx h.finish) (ht h'.start hy)
  rintro x (hx | hx) y (hy | hy)
  · exact hs hx hy
  · exact ha hx hy
  · rw [abs_sub_comm, abs_sub_comm x.1]
    exact ha hy hx
  exact ht hx hy

theorem height (hs : UnitSlope s) :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ ∀ z ∈ s, f z.1 = z.2 := by
  have hh (x : ℝ) (hx : x ∈ Prod.fst '' s) : ∃ y : ℝ, (x, y) ∈ s := by
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨_, hp⟩
  choose! f hf using hh
  have hl : LipschitzOnWith 1 f (Prod.fst '' s) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact hs (hf _ hx) (hf _ hy)
  obtain ⟨g, hg, he⟩ := hl.extend_real
  refine ⟨g, hg, fun z hz => ?_⟩
  have hm : z.1 ∈ Prod.fst '' s := ⟨z, hz, rfl⟩
  rw [← he hm]
  have h : |f z.1 - z.2| ≤ |z.1 - z.1| := hs (hf _ hm) hz
  simpa only [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] using h

/-- A chord comparison on the central part of a circle. -/
theorem chord (hp : |p.1| ≤ p.2) (hq : |q.1| ≤ q.2)
    (hy : 0 < p.2 + q.2) (he : square p = square q) :
    |p.2 - q.2| ≤ |p.1 - q.1| := by
  have hu : (p.2 - q.2) * (p.2 + q.2) = (q.1 - p.1) * (p.1 + q.1) := by
    unfold square dot at he
    linarith
  rw [← mul_le_mul_iff_left₀ hy, ← abs_of_pos hy, ← abs_mul, hu, abs_mul, abs_sub_comm q.1]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    ((add_le_add hp hq).trans (le_abs_self _))) (abs_nonneg _)

theorem cap_normal {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    |(normal θ).1| ≤ (normal θ).2 ∧ 0 < (normal θ).2 := by
  have h : 1 / 2 ≤ cos θ := by
    have he := sq_le_sq' (abs_le.mp hθ).1 (abs_le.mp hθ).2
    linarith only [he, one_sub_sq_div_two_le_cos (x := θ)]
  exact ⟨abs_sin_le_abs.trans (hθ.trans h), (by norm_num : (0 : ℝ) < 1/2).trans_le h⟩

theorem arc {u v : Plane} {a : ℝ} (hu : NearTop a u) (hv : NearTop a v)
    (ha : 16 * a ≤ 1 / 2) (p : Plane) (s : ℝ) : UnitSlope (arcSection p u v s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have h₁ := cap_normal ((hu.intermediate hv hx).trans ha)
  have h₂ := cap_normal ((hu.intermediate hv hy).trans ha)
  have hc := chord h₁.1 h₂.1 (add_pos h₁.2 h₂.2) (by simp)
  simp only [arcPath, circleArc, arcEnd, Prod.snd_add, Prod.fst_add, Prod.smul_snd,
    Prod.smul_fst, Prod.snd_sub, Prod.fst_sub, smul_eq_mul, add_sub_add_left_eq_sub,
    ← mul_sub, sub_sub_sub_cancel_right, abs_mul]
  exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)

end UnitSlope
end UniqueCFT.Geometry
end
