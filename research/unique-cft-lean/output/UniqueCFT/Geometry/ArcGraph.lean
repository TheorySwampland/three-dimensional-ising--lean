module

public import UniqueCFT.Geometry.ArcClosure
public import Mathlib.Topology.Order.IntermediateValue

/-! Horizontal graph criterion for the short arc chain. An oriented arc
is parametrized on [0,1], even when its signed radius is negative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real Set

/-- A compact horizontal graph joining p and q from left to right. -/
structure GraphSpan (s : Set Plane) (p q : Plane) : Prop where
  start : p ∈ s
  finish : q ∈ s
  compact : IsCompact s
  increasing : p.1 < q.1
  extent : Prod.fst '' s = Icc p.1 q.1
  injective : s.InjOn Prod.fst

namespace GraphSpan

variable {s t : Set Plane} {p q r z : Plane}

theorem bounds (h : GraphSpan s p q) (hz : z ∈ s) : p.1 ≤ z.1 ∧ z.1 ≤ q.1 := by
  have he : z.1 ∈ Prod.fst '' s := ⟨z, hz, rfl⟩
  rwa [h.extent] at he

theorem eq_start (h : GraphSpan s p q) (hz : z ∈ s) (he : z.1 ≤ p.1) : z = p :=
  h.injective hz h.start (le_antisymm he (h.bounds hz).1)

theorem eq_finish (h : GraphSpan s p q) (hz : z ∈ s) (he : q.1 ≤ z.1) : z = q :=
  h.injective hz h.finish (le_antisymm (h.bounds hz).2 he)

/-- Two adjacent graphs can meet only at their common endpoint. -/
theorem adjacent (h : GraphSpan s p q) (h' : GraphSpan t q r) :
    s ∩ t = {q} := by
  ext z
  constructor
  · exact fun hz => h.eq_finish hz.1 (h'.bounds hz.2).1
  · rintro rfl
    exact ⟨h.finish, h'.start⟩

/-- Gluing adjacent graph sections retains horizontal injectivity. -/
theorem join (h : GraphSpan s p q) (h' : GraphSpan t q r) : GraphSpan (s ∪ t) p r := by
  refine ⟨Or.inl h.start, Or.inr h'.finish, h.compact.union h'.compact,
    h.increasing.trans h'.increasing, ?_, ?_⟩
  · rw [image_union, h.extent, h'.extent, Icc_union_Icc_eq_Icc h.increasing.le h'.increasing.le]
  · have meet {x y : Plane} (hx : x ∈ s) (hy : y ∈ t) (he : x.1 = y.1) : x = y :=
      (h.eq_finish hx ((h'.bounds hy).1.trans_eq he.symm)).trans
        (h'.eq_start hy (he.symm.trans_le (h.bounds hx).2)).symm
    rintro x (hx | hx) y (hy | hy) he
    · exact h.injective hx hy he
    · exact meet hx hy he
    · exact (meet hy hx he.symm).symm
    · exact h'.injective hx hy he

theorem of_path {f : ℝ → Plane} (hc : Continuous f)
    (hm : StrictMonoOn (fun a => (f a).1) (Icc (0 : ℝ) 1)) :
    GraphSpan (f '' Icc 0 1) (f 0) (f 1) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨mem_image_of_mem _ h₀, mem_image_of_mem _ h₁, isCompact_Icc.image hc,
    hm h₀ h₁ zero_lt_one, ?_, ?_⟩
  · rw [image_image]
    refine Subset.antisymm ?_ (intermediate_value_Icc zero_le_one hc.fst.continuousOn)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hm.monotoneOn h₀ hx hx.1, hm.monotoneOn hx h₁ hx.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    exact congrArg f (hm.injOn hx hy he)

end GraphSpan

/-- Linear angular interpolation between two upper normals. -/
def arcAngle (u v : Plane) (t : ℝ) : ℝ := angle u + t * (angle v - angle u)

/-- Constant-speed traversal of the signed arc. -/
def arcPath (p u v : Plane) (s t : ℝ) : Plane := circleArc p u s (arcAngle u v t)

theorem arcAngle_mem (u v : Plane) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcAngle u v t ∈ Icc (-(π / 2)) (π / 2) := by
  apply uIcc_subset_Icc (arcsin_mem_Icc u.1) (arcsin_mem_Icc v.1)
  rw [mem_uIcc]
  change angle u ≤ arcAngle u v t ∧ arcAngle u v t ≤ angle v ∨
    angle v ≤ arcAngle u v t ∧ arcAngle u v t ≤ angle u
  unfold arcAngle
  rcases le_total (angle u) (angle v) with h | h
  · left
    constructor <;> nlinarith [ht.1, ht.2]
  · right
    constructor <;> nlinarith [ht.1, ht.2]

theorem arcPath_strictMono {p u v : Plane} {s : ℝ}
    (hd : 0 < s * (angle v - angle u)) :
    StrictMonoOn (fun t => (arcPath p u v s t).1) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  apply circleArc_increases (arcAngle_mem u v ha) (arcAngle_mem u v hb)
  rw [show s * (arcAngle u v b - arcAngle u v a) =
    (b - a) * (s * (angle v - angle u)) by unfold arcAngle; ring]
  exact mul_pos (sub_pos.mpr hab) hd

/-- The derivative is a positive scalar multiple of the common tangent
when the signed turn has the direction of the signed radius. -/
theorem arcPath_deriv (p u v : Plane) (s t : ℝ) :
    HasDerivAt (arcPath p u v s)
      ((s * (angle v - angle u)) • tangent (normal (arcAngle u v t))) t := by
  have hd := (((hasDerivAt_id' t).mul_const (angle v - angle u)).const_add (angle u))
  have h := (circleArc_deriv p u s (arcAngle u v t)).scomp t hd
  simp only [one_mul, smul_smul, mul_comm (angle v - angle u) s] at h
  exact h

/-- Image of the oriented arc, including both endpoints. -/
def arcSection (p u v : Plane) (s : ℝ) : Set Plane := arcPath p u v s '' Icc 0 1

theorem arcSection_graph {p u v : Plane} {s : ℝ}
    (hu : normal (angle u) = u) (hv : normal (angle v) = v)
    (hd : 0 < s * (angle v - angle u)) :
    GraphSpan (arcSection p u v s) p (arcEnd p u v s) := by
  have hc : Continuous (arcPath p u v s) :=
    continuous_iff_continuousAt.mpr fun t => (arcPath_deriv p u v s t).continuousAt
  have h := GraphSpan.of_path hc (arcPath_strictMono hd)
  have h0 : arcPath p u v s 0 = p := by simp [arcPath, circleArc, arcEnd, arcAngle, hu]
  have h1 : arcPath p u v s 1 = arcEnd p u v s := by
    simp [arcPath, circleArc, arcAngle, hv]
  rwa [h0, h1] at h

end UniqueCFT.Geometry
end
