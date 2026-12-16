module

public import UniqueCFT.Geometry.Sector.Wing
public import UniqueCFT.Geometry.Pulse.ArmSlice
public import UniqueCFT.Geometry.Pulse.TubeGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One strict spacelike graph contains the closed disk and both
sweeps. On a segment in the two projected coordinates the intercept
on the starting rim transfers the strict bound to the full disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Wing

open Wedge Pulse Set

variable {R L k C u x : ℝ} {p : Point} {i : Bool} {b c : ℝ → ℝ}

private def base (R : ℝ) : Set Point :=
  {p | p.1 = p.2.2 ∧ p.2.2 ∈ Icc (-R) R ∧ |p.2.1| ≤ width R p.2.2}

private theorem base_bound (R : ℝ) : Slice.Bound (base R) (base R) := by
  refine ⟨1,one_pos,fun p hp q hq => ?_⟩
  rw [Slice.square_eq,show time p = 0 by simp [time,hp.1],
    show time q = 0 by simp [time,hq.1],sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero,one_mul]
  exact sq_nonneg _

private theorem cross_bound (hC : 0 < C) (hp : p.2.2 ∈ Icc (-R) R)
    (hpx : width R p.2.2 ≤ orient i p.2.1)
    (hb : ∀ v ∈ Icc (-R) R, time p ^ 2 ≤ C * Slice.square p (rim R i v))
    (hu : u ∈ Icc (-R) R) (hx : |x| ≤ width R u) :
    time p ^ 2 ≤ C * Slice.square p (u,x,u) := by
  let X := fun t : ℝ => (1-t)*p.2.1 + t*x
  let U := fun t : ℝ => (1-t)*p.2.2 + t*u
  let F := fun t : ℝ => orient i (X t) - width R (U t)
  have hf : Continuous F := by unfold F X U; fun_prop
  have h₀ : 0 ≤ F 0 := by simpa [F,X,U] using sub_nonneg.mpr hpx
  have h₁ : F 1 ≤ 0 := by
    have h : orient i x ≤ |x| := by cases i; exact neg_le_abs _; exact le_abs_self _
    simpa [F,X,U] using sub_nonpos.mpr (h.trans hx)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn
    (show (0:ℝ) ∈ Icc (F 1) (F 0) from ⟨h₁,h₀⟩)
  have hu' : U t ∈ Icc (-R) R :=
    convex_Icc (𝕜 := ℝ) (-R) R hp hu (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have he' : rim R i (U t) = (U t,X t,U t) := by
    have ht' : orient i (X t) = width R (U t) := sub_eq_zero.mp he
    rw [rim,← ht',orient_twice]
  have hl := hb _ hu'
  rw [he'] at hl
  have hs : Slice.square p (U t,X t,U t) ≤ t * Slice.square p (u,x,u) := by
    rw [← sub_nonneg,show t * Slice.square p (u,x,u) - Slice.square p (U t,X t,U t) =
      t*(1-t)*((p.2.2-u)^2+(p.2.1-x)^2) by simp only [Slice.square,U,X]; ring]
    exact mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h := hl.trans (mul_le_mul_of_nonneg_left hs hC.le)
  rcases ht.1.eq_or_lt with ht₀ | ht₀
  · rw [← ht₀,zero_mul,mul_zero] at h
    rw [Slice.square_eq,show time (u,x,u) = 0 by simp [time],sub_zero]
    exact h.trans (mul_nonneg hC.le (sub_nonneg.mpr (h.trans (sq_nonneg _))))
  have hn := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) hC
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (nonneg_of_mul_nonneg_right hn ht₀) ht.2) hC.le)

private theorem arm_base (hL : 0 ≤ L) (hb : b 0 = 0) (hc : c 0 = 0)
    (ha : Advances R L b) (h : Slice.Bound (capSurface R L i b c) (capSurface R L i b c)) :
    Slice.Bound (capSurface R L i b c) (base R) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  rintro p hp ⟨q,x,u⟩ ⟨he,hu,hx⟩
  change q = u at he
  subst q
  rw [show time (u,x,u) = 0 by simp [time],sub_zero]
  have hr (v : ℝ) (hv : v ∈ Icc (-R) R) : rim R i v ∈ capSurface R L i b c :=
    ⟨0,left_mem_Icc.mpr hL,v,hv,by simp [cap,hb,hc,rim]⟩
  have ht (v : ℝ) (hv : v ∈ Icc (-R) R) : time p ^ 2 ≤ C * Slice.square p (rim R i v) := by
    simpa only [show time (rim R i v) = 0 by simp [time,rim],sub_zero] using h p hp _ (hr _ hv)
  apply cross_bound hC _ _ ht hu hx
  · obtain ⟨a,_,v,hv,rfl⟩ := hp
    exact hv
  · obtain ⟨a,ha',v,hv,rfl⟩ := hp
    simp only [cap,orient_twice,add_assoc]
    exact le_add_of_nonneg_right (ha a ha' v hv)

private theorem arm_cross (ha : Advances R L b)
    (h : Slice.Bound (capSurface R L true b c) (capSurface R L true b c)) :
    Slice.Bound (capSurface R L true b c) (capSurface R L false b c) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  rintro _ ⟨a,ha',u,hu,rfl⟩ _ ⟨d,hd,v,hv,rfl⟩
  have h₁ := h _ ⟨a,ha',u,hu,rfl⟩ _ ⟨d,hd,v,hv,rfl⟩
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have hu' : 0 ≤ width R u + a + b a * u := by
    rw [add_assoc]
    exact add_nonneg (Real.sqrt_nonneg _) (ha a ha' u hu)
  have hv' : 0 ≤ width R v + d + b d * v := by
    rw [add_assoc]
    exact add_nonneg (Real.sqrt_nonneg _) (ha d hd v hv)
  simp only [Slice.square,cap,orient_true,orient_false,sub_neg_eq_add]
  exact add_le_add_right (by nlinarith only [mul_nonneg hu' hv']) _

theorem exists_slice (hR : 0 < R) (hL : 0 < L) (hk : |k| * R < 1) :
    ∃ f : Slice, (∀ u ∈ Icc (-R) R, ∀ x : ℝ, |x| ≤ width R u → (u,x,u) ∈ f.graph) ∧
      ∀ i, capSurface R L i (fun a => k*a) (fun a => k*a^2) ⊆ f.graph := by
  let b := fun a : ℝ => k*a
  let c := fun a : ℝ => k*a^2
  have hb (x y : ℝ) : |b x - b y| ≤ |k| * |x-y| := by rw [show b x - b y = k*(x-y) from
    (mul_sub _ _ _).symm,abs_mul]
  have hc (t : ℝ) : HasDerivAt c (2*b t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul k using 1
    simp [b]
    ring
  have hb₀ : b 0 = 0 := by simp [b]
  have hc₀ : c 0 = 0 := by simp [c]
  have ha : Advances R L b := advances_of_bound (abs_nonneg _) hk hb hb₀
  have hs := capSurface_bound hR hL (abs_nonneg _) hk hc hb hb₀
  have ht (i : Bool) := arm_base hL.le hb₀ hc₀ ha (hs i)
  have hm := (hs true).union (hs false) (arm_cross ha (hs true))
  obtain ⟨f,hf⟩ := (hm.union (base_bound R) ((ht true).union_left (ht false))).slice
  refine ⟨f,fun _ hu _ hx => hf (Or.inr ⟨rfl,hu,hx⟩),?_⟩
  rintro (_|_) p hp
  · exact hf (Or.inl (Or.inr hp))
  exact hf (Or.inl (Or.inl hp))

end UniqueCFT.Geometry.Sector.Wing
end
