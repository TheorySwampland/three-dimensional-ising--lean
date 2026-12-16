module

public import UniqueCFT.Geometry.Pulse.ArmCausal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extend the spacelike graph of an outward-moving semicircle to
include the other half of its initial rim. The latter is no closer
to any swept point than the initial rim on the moving side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {R L : ℝ} {b c : ℝ → ℝ} {right : Bool} {f : Slice}

/-- Longitudinal displacement of each null-coordinate slice. -/
def Advances (R L : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ a ∈ Icc 0 L, ∀ u ∈ Icc (-R) R, 0 ≤ a + b a * u

theorem advances_of_bound {K : ℝ} (hK : 0 ≤ K) (hk : K * R < 1)
    (hb : ∀ x y, |b x - b y| ≤ K * |x-y|) (hb₀ : b 0 = 0) : Advances R L b := by
  intro a ha u hu
  have h : |b a| ≤ K * a := by simpa [hb₀, abs_of_nonneg ha.1] using hb a 0
  have he := mul_le_mul h (abs_le.mpr hu) (abs_nonneg _) (mul_nonneg hK ha.1)
  rw [← abs_mul] at he
  have hw := mul_le_mul_of_nonneg_right hk.le ha.1
  linarith only [hw, (abs_le.mp he).1]

structure TubeGraph (f : Slice) (R L : ℝ) (right : Bool) (b c : ℝ → ℝ) : Prop where
  sweep : ∀ a ∈ Icc 0 L, ∀ u ∈ Icc (-R) R, cap R right a (b a) (c a) u ∈ f.graph
  circle : ∀ i, ∀ u ∈ Icc (-R) R, rim R i u ∈ f.graph

private theorem rim_distance {p : Point} (hp : 0 ≤ orient right p.2.1) (u : ℝ) :
    dist (position p) (position (rim R right u)) ≤
    dist (position p) (position (rim R (!right) u)) := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  have hw : 0 ≤ width R u := Real.sqrt_nonneg _
  cases right <;> simp only [Complex.sub_re, Complex.sub_im, position, rim, Bool.not_true,
    Bool.not_false, orient_true, orient_false] at hp ⊢ <;> nlinarith [mul_nonneg hp hw]

theorem TubeGraph.extend (hL : 0 ≤ L) (hb : b 0 = 0) (hc : c 0 = 0)
    (h : Advances R L b)
    (hf : ∀ a ∈ Icc 0 L, ∀ u ∈ Icc (-R) R, cap R right a (b a) (c a) u ∈ f.graph) :
    ∃ g : Slice, TubeGraph g R L right b c := by
  let A := {p ∈ f.graph | 0 ≤ orient right p.2.1}
  let B := rim R (!right) '' Icc (-R) R
  have hr (u : ℝ) (hu : u ∈ Icc (-R) R) : rim R right u ∈ f.graph := by
    simpa [hb,hc,rim,cap] using hf 0 (left_mem_Icc.mpr hL) u hu
  have ht (i : Bool) (u : ℝ) : time (rim R i u) = 0 := by simp [time, rim]
  have hs (x y : Point) (hx : x ∈ f.graph) (hy : y ∈ f.graph) :
      dist (time x) (time y) ≤ f.speed * dist (position x) (position y) := by
    rw [← hx, ← hy]
    exact f.lip.dist_le_mul _ _
  have hm : ∀ p ∈ A, ∀ q ∈ B,
      dist (time p) (time q) ≤ f.speed * dist (position p) (position q) := by
    rintro p hp _ ⟨u,hu,rfl⟩
    rw [ht, ← ht right u]
    exact (hs p _ hp.1 (hr u hu)).trans
      (mul_le_mul_of_nonneg_left (rim_distance hp.2 u) f.speed.coe_nonneg)
  obtain ⟨g,hg⟩ := Slice.extend (E := A ∪ B) f.strict (by
    rintro x (hx|hx) y (hy|hy)
    · exact hs _ _ hx.1 hy.1
    · exact hm _ hx _ hy
    · rw [dist_comm, dist_comm (position x)]
      exact hm _ hy _ hx
    · obtain ⟨u,_,rfl⟩ := hx
      obtain ⟨v,_,rfl⟩ := hy
      rw [ht,ht,dist_self]
      exact mul_nonneg f.speed.coe_nonneg dist_nonneg)
  refine ⟨g, ⟨fun a ha u hu => hg (Or.inl ⟨hf _ ha _ hu, ?_⟩), ?_⟩⟩
  · simp only [cap, orient_twice, add_assoc]
    exact add_nonneg (Real.sqrt_nonneg _) (h _ ha _ hu)
  · intro i u hu
    by_cases hi : i = right
    · subst i
      apply hg
      exact Or.inl ⟨hr _ hu, by simp [rim, width]⟩
    have he : i = !right := by cases i <;> cases right <;> simp_all only [Bool.not_false,
      Bool.not_true, not_true_eq_false]
    rw [he]
    exact hg (Or.inr (mem_image_of_mem _ hu))

end UniqueCFT.Geometry.Pulse
end
