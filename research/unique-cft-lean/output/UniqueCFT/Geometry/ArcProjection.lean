module

public import UniqueCFT.Geometry.ArcCenter
public import UniqueCFT.Geometry.ArcTangent
public import UniqueCFT.Geometry.RepairHeight

/-! On the retained part of the disk, the projection toward each
support center is no larger than at an appropriate endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.FourArc

open Set

def Remote (a : ℝ) (n : Plane) : Prop :=
  n.1 ≤ 0 ∨ (n₄ a).1 ≤ n.1 ∨ n.2 ≤ 0

variable {R r a : ℝ} {n : Plane}

private theorem coord (hn : square n = 1) : n.1 ≤ 1 ∧ n.2 ≤ 1 := by
  unfold square dot at hn
  exact ⟨by nlinarith [sq_nonneg n.2], by nlinarith [sq_nonneg n.1]⟩

private theorem vertical {u : Plane} (hu : Up u) (hn : square n = 1)
    (hx : 0 ≤ u.1) (hy : u.1 ≤ n.1) : n.2 ≤ u.2 := by
  have he := hu.unit.trans hn.symm
  unfold square dot at he
  have ht := sq_le_sq₀ hx (hx.trans hy) |>.mpr hy
  have hi := hu.pos
  nlinarith only [he, ht, hi]

theorem Ordered.project₁ (h : Ordered a) (hn : square n = 1) (hr : Remote a n) :
    dot (n₀ a + n₁ a) n ≤ dot (n₀ a + n₁ a) (n₀ a) := by
  have he : dot (n₀ a) n = n.2 := by simp [n₀, dot]
  have hf : dot (n₁ a) (n₀ a) = (n₁ a).2 := by simp [n₀, dot]
  rw [dot_add, dot_add, hf, he, show dot (n₀ a) (n₀ a) = 1 from h.up₀.unit]
  have hl := dot_le_one h.up₁.unit hn
  rcases hr with hu | hu | hu
  · apply add_le_add (coord hn).2
    unfold dot
    linarith only [mul_nonpos_of_nonneg_of_nonpos h.first_pos.le hu,
      mul_le_mul_of_nonneg_left (coord hn).2 h.up₁.pos.le]
  · linarith only [hl, vertical h.up₁ hn h.first_pos.le (h.early.trans hu)]
  linarith only [hl, hu, h.up₁.pos]

private theorem project₂_left (h : Ordered a) (hn : square n = 1)
    (hr : n.1 ≤ 0 ∨ n.2 ≤ 0) : dot (n₀ a + n₁ a - n₂ a) n ≤ 1 := by
  have hx : (n₁ a).1 - (n₂ a).1 ∈ Icc (0 : ℝ) 1 := by
    have h₁ := abs_le.mp (h.first.narrow h.small)
    have h₂ := abs_le.mp (h.second.narrow h.small)
    exact ⟨sub_nonneg.mpr h.mixed.1.le, by linarith⟩
  have hy : 1 + (n₁ a).2 - (n₂ a).2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [h.up₁.pos, h.up₂.bounded.2], by linarith [h.height]⟩
  simp only [dot, n₀, normal_zero, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, zero_add]
  rcases hr with hu | hu
  · linarith only [hy.2, mul_nonpos_of_nonneg_of_nonpos hx.1 hu,
      mul_le_mul_of_nonneg_left (coord hn).2 hy.1]
  linarith only [hx.2, mul_nonpos_of_nonneg_of_nonpos hy.1 hu,
    mul_le_mul_of_nonneg_left (coord hn).1 hx.1]

theorem Ordered.project₂ (h : Ordered a) (hn : square n = 1) (hr : Remote a n) :
    dot ((2 : ℝ) • n₄ a - n₃ a) n ≤ dot ((2 : ℝ) • n₄ a - n₃ a) (n₄ a) := by
  by_cases hu : (n₄ a).1 ≤ n.1
  · have hv := vertical h.up₄ hn h.last_pos.le hu
    have h₁ := mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr h.mixed.2.2.le)
    have h₂ := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h.exit)
    have hh := dot_le_one h.up₄.unit hn
    have he := h.up₄.unit
    simp only [dot, square, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    linarith only [h₁,h₂,hh,he]
  have ht : n.1 ≤ 0 ∨ n.2 ≤ 0 := by unfold Remote at hr; tauto
  have he : (2 : ℝ) • n₄ a - n₃ a = n₀ a + n₁ a - n₂ a := by
    have hb := normal_balance a
    rw [← hb]
    abel
  apply le_trans (b := 1)
  · rw [he]
    exact project₂_left h hn ht
  rw [dot_sub, dot_smul, show dot (n₄ a) (n₄ a) = 1 from h.up₄.unit]
  linarith only [dot_le_one h.up₃.unit h.up₄.unit]

theorem remote_base {T : ℝ} (hT : 0 < T) {z : Plane}
    (hz : z ∈ retainedCircle T ((T : ℝ) • n₀ a) (T • n₄ a)) :
    ∃ n, square n = 1 ∧ Remote a n ∧ z = T • n := by
  let n := T⁻¹ • z
  have he : z = T • n := (smul_inv_smul₀ hT.ne' z).symm
  have hu : square n = 1 := by
    rw [show n = T⁻¹ • z from rfl, square_smul, hz.1]
    field_simp
  refine ⟨n, hu, ?_, he⟩
  have hh := hz.2
  rw [he] at hh
  simp only [n₀, normal_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
    mul_le_mul_iff_right₀ hT] at hh
  exact hh.imp (fun hl => nonpos_of_mul_nonpos_right hl hT)
    (fun h => h.imp id (fun hr => nonpos_of_mul_nonpos_right hr hT))

end UniqueCFT.Geometry.FourArc
end
