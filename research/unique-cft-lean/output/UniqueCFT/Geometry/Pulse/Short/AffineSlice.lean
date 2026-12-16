module

public import UniqueCFT.Geometry.Pulse.Short.AffineGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A seam with unbounded tails and the fixed planar annulus have a
common strict graph. On the bounded part a compact clipping gives the
section. Far away the transverse square controls the linear growth. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short.AffineRemote

open Wedge Set

variable {w L x : ℝ} {f g : Profile} (h : AffineRemote w g) (k : Inner w f)

include h k

private theorem seam_bound :
    Slice.Bound (range (profileEdge (g+f))) (range (profileEdge (g+f))) := by
  obtain ⟨A,_,ha⟩ := h.slope
  obtain ⟨B,_,hb⟩ := k.slope
  have hs : Slope (g+f) (A+B) := by
    intro y z
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (ha _ _) (hb _ _))
  refine ⟨(A+B)^2+1,by positivity,?_⟩
  rintro _ ⟨y,rfl⟩ _ ⟨z,rfl⟩
  have he := pow_le_pow_left₀ (abs_nonneg _) (hs y z) 2
  rw [sq_abs,mul_pow,sq_abs] at he
  simp only [Slice.square,profileEdge,time,sub_self,zero_mul,zero_add]
  linarith only [he,sq_nonneg (y-z),sq_nonneg ((g+f) z-(g+f) y)]

private theorem far_bound (hs : Slope g L) (hx : 4*w ≤ |x|)
    (hl : 16*w*L ≤ |x|) {z : ℂ} (hz : z ∈ annulus w) :
    (time (profileEdge (g+f) x) - time (plane z))^2 ≤
      (2*L^2+1)*Slice.square (profileEdge (g+f) x) (plane z) := by
  have h₁ := (Complex.abs_re_le_norm z).trans hz.2
  have h₂ := (Complex.abs_im_le_norm z).trans hz.2
  have ha : |x|/2 ≤ |x-z.re| := by linarith only [abs_sub_abs_le_abs_sub x z.re,h₁,hx]
  have hb := pow_le_pow_left₀ (div_nonneg (abs_nonneg x) zero_le_two) ha 2
  rw [div_pow,sq_abs,sq_abs] at hb
  have hc := (le_abs_self (z.im*g x)).trans (by
    rw [abs_mul]; exact mul_le_mul h₂ (h.growth hs x) (abs_nonneg _) ((abs_nonneg _).trans h₂) :
      |z.im*g x| ≤ 2*w*(L*|x|))
  have hd := mul_le_mul_of_nonneg_right hl (abs_nonneg x)
  rw [← sq |x|,sq_abs] at hd
  have ht : x^2/8 ≤ (0-z.im)*(g x-z.im)+(x-z.re)^2 := by
    linarith only [hb,hc,hd,sq_nonneg z.im]
  have hu := pow_le_pow_left₀ (abs_nonneg _) (h.growth hs x) 2
  rw [sq_abs,mul_pow,sq_abs] at hu
  have hf := k.zero_far (x := x) (by linarith only [h.pos,hx])
  rw [time_plane,sub_zero]
  simp only [Slice.square,profileEdge,plane,time,Pi.add_apply,hf,add_zero]
  linarith only [hu,ht,mul_le_mul_of_nonneg_left ht (sq_nonneg L),sq_nonneg x]

theorem annulus_bound :
    Slice.Bound (range (profileEdge (g+f))) (plane '' annulus w) := by
  obtain ⟨L,_,hs⟩ := h.slope
  obtain ⟨n,hn⟩ := exists_nat_gt (max (4*w) (16*w*L))
  obtain ⟨u,hu,_,he⟩ := h.clip n
  obtain ⟨σ,hσ,ha⟩ := hu.slice k
  let E := fun x => profileEdge (g+f) x
  have hi : E '' {x : ℝ | |x| ≤ n} ⊆ σ.graph := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [E,profileEdge,Pi.add_apply,he x hx] using hσ.seam x
  have hb : Slice.Bound (E '' {x : ℝ | n ≤ |x|}) (plane '' annulus w) := by
    refine ⟨2*L^2+1,by positivity,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩
    exact h.far_bound k hs ((le_max_left _ _).trans (hn.le.trans hx))
      ((le_max_right _ _).trans (hn.le.trans hx)) hz
  refine ((σ.bound.mono hi ha).union_left hb).mono ?_ Subset.rfl
  rintro _ ⟨x,rfl⟩
  rcases le_total |x| (n:ℝ) with hx|hx
  · exact .inl ⟨x,hx,rfl⟩
  exact .inr ⟨x,hx,rfl⟩

theorem slice : ∃ σ : Slice, Spans σ (g+f) ∧ plane '' annulus w ⊆ σ.graph := by
  obtain ⟨σ,hσ⟩ := ((seam_bound h k).union (Slice.bound_plane _) (h.annulus_bound k)).slice
  exact ⟨σ,⟨fun x => hσ (.inl ⟨x,rfl⟩)⟩,fun _ hx => hσ (.inr hx)⟩

end UniqueCFT.Geometry.Pulse.Short.AffineRemote
end
