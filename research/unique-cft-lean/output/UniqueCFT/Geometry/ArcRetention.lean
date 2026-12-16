module

public import UniqueCFT.Geometry.ArcProjection
public import UniqueCFT.Geometry.ArcSeparation
public import UniqueCFT.Geometry.ArcWall

/-! The retained portion of the original circle stays outside all
four open supports. Accordingly the entire wall avoids each open disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.FourArc

open Set

variable {g : CapGraph} {R r a : ℝ} {z : Plane}

theorem Patch.safe_base (h : Patch g R r a) (ho : Ordered a)
    (hz : z ∈ retainedCircle (R + 2*r) (p₀ R r a) (p₄ R r a)) : Outside R r a z := by
  have ht : 0 < R + 2*r := by linarith [h.outer,h.inner]
  have hd := add_pos h.outer h.inner
  have hg := (h.tiny.graph h.outer h.inner).1
  have h₀ : Outside R r a (p₀ R r a) := h.safe_chain (by
    have he : p₀ R r a = (0,R+2*r) := by ext <;> simp [p₀,n₀]
    rw [he]
    exact hg.start)
  have h₄ := h.safe_chain hg.finish
  rw [closure] at hz h₄
  obtain ⟨n, hn, hr, rfl⟩ := remote_base ht hz
  refine ⟨radial_clear ht.le hn ho.up₀.unit ?_ h₀.first,
    radial_clear ht.le hn ho.up₀.unit ?_ h₀.second,
    radial_clear ht.le hn ho.up₄.unit ?_ h₄.third,
    radial_clear ht.le hn ho.up₄.unit ?_ h₄.fourth⟩
  · rw [center₀, dot_smul, dot_smul, show dot (n₀ a) (n₀ a) = 1 from ho.up₀.unit]
    exact mul_le_mul_of_nonneg_left (dot_le_one ho.up₀.unit hn) hd.le
  · rw [center₁, dot_smul, dot_smul]
    exact mul_le_mul_of_nonneg_left (ho.project₁ hn hr) hd.le
  · rw [center₂_end, dot_smul, dot_smul]
    exact mul_le_mul_of_nonneg_left (ho.project₂ hn hr) hd.le
  rw [center₃, dot_smul, dot_smul, show dot (n₄ a) (n₄ a) = 1 from ho.up₄.unit]
  exact mul_le_mul_of_nonneg_left (dot_le_one ho.up₄.unit hn) (by positivity)

theorem Patch.safe_wall (h : Patch g R r a) (ho : Ordered a) {w : ℂ} (hw : w ∈ g.wall) :
    Outside R r a (w.re, w.im) := by
  rcases hw with ⟨x,hx,rfl⟩ | ⟨ht, hx⟩
  · have hs : x ∈ Prod.fst '' chain R r a := by
      rw [(h.tiny.graph h.outer h.inner).1.extent, ← h.endx]
      exact hx
    obtain ⟨p,hp,rfl⟩ := hs
    change Outside R r a (p.1,g.height p.1)
    rw [h.trace _ hp]
    exact h.safe_chain hp
  apply h.safe_base ho
  constructor
  · change Complex.normSq w = _
    rw [← Complex.sq_norm, ht, h.radius]
  have he : (p₀ R r a).1 = 0 := by simp [p₀,n₀]
  rw [he, ← h.endx]
  exact hx

end UniqueCFT.Geometry.FourArc
end
