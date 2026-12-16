module

public import UniqueCFT.Geometry.Pulse.Develop
import Mathlib.Tactic.Linarith

/-!
The static disk and arms are precisely the domains of dependence of
their open horizontal sections. The proof uses the closed causal ball
at time zero and tests its first encounter with the boundary.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology

open Wedge Metric
open scoped Pointwise

variable {p q : Point} {z : ℂ} {U V : Set ℂ}


variable {R L : ℝ} {right : Bool}

private theorem rim_projection {z : ℂ} (h : |z.re| = width R z.im) :
    ∃ r : Bool, plane z = rim R r z.im := by
  rcases le_total 0 z.re with hp | hn
  · rw [abs_of_nonneg hp] at h
    exact ⟨true, by simp [plane, rim, h]⟩
  · rw [abs_of_nonpos hn] at h
    exact ⟨false, by simp [plane, rim, ← h]⟩

private theorem width_zero (h : |z.im| = R) : width R z.im = 0 := by
  rw [width, ← h, sq_abs, sub_self, Real.sqrt_zero]

private theorem cap_zero (R : ℝ) (r : Bool) (x u : ℝ) :
    cap R r x 0 0 u = (u, orient r (width R u + x), u) := by simp [cap]

theorem develop_disk (R : ℝ) : develop (plane ⁻¹' disk R) = disk R := by
  ext p
  constructor
  · intro hp
    have hx := plane_mem_disk.mp (show plane (foot p) ∈ disk R from hp (foot_mem p))
    refine mem_disk_iff.mpr ⟨hx.1, hx.2, ?_⟩
    intro r u _
    by_contra hn
    let z : ℂ := ⟨orient r (width R u), u⟩
    have hz : z ∈ shadow p := mem_shadow.mpr hn
    have he := (plane_mem_disk.mp (show plane z ∈ disk R from hp hz)).2
    cases r <;> simp [z] at he <;> linarith [le_abs_self (width R u)]
  · intro hp
    obtain ⟨hy, hx, htest⟩ := mem_disk_iff.mp hp
    let F (z : ℂ) := min (R - |z.im|) (width R z.im - |z.re|)
    have he : plane ⁻¹' disk R = {z | 0 < F z} := by
      ext z
      simp only [mem_preimage, plane_mem_disk, F, mem_ofPred_eq, lt_min_iff, sub_pos]
    rw [he]
    refine develop_of_positive (by unfold F; fun_prop)
      (lt_min (sub_pos.mpr hy) (sub_pos.mpr hx)) ?_
    intro z hz
    have hl : |z.im| ≤ R := sub_nonneg.mp ((le_min_iff.mp hz.ge).1)
    have hu : |z.re| ≤ width R z.im := sub_nonneg.mp ((le_min_iff.mp hz.ge).2)
    have he' : |z.re| = width R z.im := by
      rcases hl.eq_or_lt with h | h
      · exact hu.antisymm ((width_zero h).trans_le (abs_nonneg _))
      · exact hu.eq_or_lt.resolve_right fun hx =>
          (lt_min (sub_pos.mpr h) (sub_pos.mpr hx)).ne hz.symm
    obtain ⟨r, hr⟩ := rim_projection he'
    rw [hr]
    exact htest r z.im (abs_le.mp hl)

private theorem arm_mem (p : Point) :
    p ∈ arm R L right 0 0 ↔ outside R right p ∧ orient right p.2.1 < width R p.2.2 + L ∧
      ∀ q ∈ boundary R, spacelike p (cap R right (q.2 * L) 0 0 q.1) := by
  rw [arm_eq_rawArm R L right continuous_zero continuous_zero]
  simp only [rawArm, mem_ofPred_eq, Pi.zero_apply, zero_mul, add_zero]

private theorem arm_develop_mem (hp : p ∈ develop (plane ⁻¹' arm R L right 0 0)) :
    p ∈ arm R L right 0 0 := by
  have hx := plane_mem_arm.mp
    (show plane (foot p) ∈ arm R L right 0 0 from hp (foot_mem p))
  refine (arm_mem p).mpr ⟨⟨hx.1, hx.2.1, ?_⟩, hx.2.2, ?_⟩
  · intro u _
    by_contra hn
    let z : ℂ := ⟨orient right (width R u), u⟩
    have hz : z ∈ shadow p := mem_shadow.mpr hn
    have he := (plane_mem_arm.mp (show plane z ∈ arm R L right 0 0 from hp hz)).2.1
    simp only [z, orient_twice, lt_self_iff_false] at he
  · intro q hq
    by_contra hn
    rw [cap_zero] at hn
    let z : ℂ := ⟨orient right (width R q.1 + q.2 * L), q.1⟩
    have hz : z ∈ shadow p := mem_shadow.mpr hn
    obtain ⟨hy, _, hu⟩ := plane_mem_arm.mp (show plane z ∈ arm R L right 0 0 from hp hz)
    rcases hq with he | he
    · simp only [z, orient_twice, show q.2 = 1 from he.2, one_mul, lt_self_iff_false] at hu
    · change |q.1| < R at hy
      rcases he.1 with h | h
      · exact (abs_lt.mp hy).1.ne' h
      · exact (abs_lt.mp hy).2.ne h


private theorem cap_of_width (right : Bool) {x : ℝ}
    (hx : orient right z.re = width R z.im + x) :
    plane z = cap R right x 0 0 z.im := by
  rw [cap_zero, ← hx, orient_twice]
  rfl

theorem develop_arm (R L : ℝ) (right : Bool) :
    develop (plane ⁻¹' arm R L right 0 0) = arm R L right 0 0 := by
  refine Subset.antisymm (fun _ hp => arm_develop_mem hp) ?_
  intro p hp
  obtain ⟨⟨hy, hx, htest⟩, hu, hcap⟩ := (arm_mem p).mp hp
  have hL : 0 < L := by linarith only [hx, hu]
  let F (z : ℂ) := min (R - |z.im|) (min (orient right z.re - width R z.im)
    (width R z.im + L - orient right z.re))
  have he : plane ⁻¹' arm R L right 0 0 = {z | 0 < F z} := by
    ext z
    simp only [mem_preimage, plane_mem_arm, F, mem_ofPred_eq, lt_min_iff, sub_pos]
  rw [he]
  refine develop_of_positive (by unfold F; fun_prop) (lt_min (sub_pos.mpr hy)
    (lt_min (sub_pos.mpr hx) (sub_pos.mpr hu))) ?_
  intro z hz
  have ha : |z.im| ≤ R := sub_nonneg.mp ((le_min_iff.mp hz.ge).1)
  have hb : width R z.im ≤ orient right z.re :=
    sub_nonneg.mp ((le_min_iff.mp (le_min_iff.mp hz.ge).2).1)
  have hc : orient right z.re ≤ width R z.im + L :=
    sub_nonneg.mp ((le_min_iff.mp (le_min_iff.mp hz.ge).2).2)
  rcases hb.eq_or_lt with h | h
  · have h' : plane z = rim R right z.im := by rw [rim, h, orient_twice]; rfl
    rw [h']
    exact htest _ (abs_le.mp ha)
  rcases hc.eq_or_lt with h' | h'
  · rw [cap_of_width right h']
    simpa only [one_mul] using hcap (z.im,1) (Or.inl ⟨abs_le.mp ha, rfl⟩)
  have hu' : |z.im| = R := ha.eq_or_lt.resolve_right fun he =>
    (lt_min (sub_pos.mpr he) (lt_min (sub_pos.mpr h) (sub_pos.mpr h'))).ne hz.symm
  have hz' : z.im ∈ ({-R, R} : Set ℝ) := by
    rcases le_total 0 z.im with h₀ | h₀
    · exact Or.inr (by rw [abs_of_nonneg h₀] at hu'; exact hu')
    · rw [abs_of_nonpos h₀] at hu'
      exact Or.inl (show z.im = -R by linarith only [hu'])
  let t := (orient right z.re - width R z.im) / L
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hb) hL.le, (div_le_one hL).mpr (by linarith only [hc])⟩
  have he' : orient right z.re = width R z.im + t * L := by
    rw [show t * L = orient right z.re - width R z.im from div_mul_cancel₀ _ hL.ne']
    ring
  rw [cap_of_width right he']
  exact hcap (z.im,t) (Or.inr ⟨hz', ht⟩)

end UniqueCFT.Geometry.Pulse
end
