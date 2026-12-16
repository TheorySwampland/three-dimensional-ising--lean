module

public import UniqueCFT.Geometry.Pulse.Short.Contact
public import UniqueCFT.Geometry.Pulse.SliceTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common graph with an exactly horizontal annulus surrounding
the local change. The speed of the graph may depend on both profiles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set Metric

variable {w x : ℝ} {g f : Profile} {z : ℂ}

def annulus (w : ℝ) := {z : ℂ | w/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2*w}

theorem compact_annulus (w : ℝ) : IsCompact (annulus w) := by
  have he : annulus w = closedBall 0 (2*w) \ ball 0 (w/2) := by
    ext z
    simp only [annulus,mem_ofPred_eq,mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt]
    exact and_comm
  rw [he]
  exact (isCompact_closedBall _ _).diff isOpen_ball

theorem inner_shadow (hw : 0 < w) (hx : |x| ≤ w/8) {b : ℝ} (h₀ : 0 ≤ b) (hb : b ≤ w/8)
    (hz : z ∈ shadow (0,x,b)) :
    ‖z‖ < w/2 ∧ 0 ≤ z.im ∧ z.im ≤ b := by
  have ht := mem_shadow.mp hz
  simp only [spacelike,plane,not_lt] at ht
  have hu : 0 ≤ z.im := le_of_not_gt fun he => by
    linarith only [mul_pos (sub_pos.mpr he) (sub_pos.mpr (he.trans_le h₀)),ht,
      sq_nonneg (x-z.re)]
  have hv : z.im ≤ b := le_of_not_gt fun he => by
    linarith only [mul_pos_of_neg_of_neg (sub_neg.mpr (h₀.trans_lt he)) (sub_neg.mpr he),ht,
      sq_nonneg (x-z.re)]
  have hd : |x-z.re| ≤ b := by
    rw [← sq_le_sq₀ (abs_nonneg _) h₀,sq_abs]
    linarith only [ht,sq_nonneg (z.im-b/2),sq_nonneg b]
  have he := abs_sub x (x-z.re)
  rw [sub_sub_cancel] at he
  refine ⟨(Complex.norm_le_abs_re_add_abs_im z).trans_lt ?_,hu,hv⟩
  rw [abs_of_nonneg hu]
  linarith only [he,hx,hb,hd,hv,hw]

private theorem seam_bound (h : Regular g) :
    Slice.Bound (range (profileEdge g)) (range (profileEdge g)) := by
  obtain ⟨K,_,hk⟩ := h.slope
  refine ⟨K^2+1,by positivity,?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  have he := pow_le_pow_left₀ (abs_nonneg _) (hk x y) 2
  rw [sq_abs,mul_pow,sq_abs] at he
  simp only [Slice.square,profileEdge,time,sub_self,zero_mul,zero_add]
  linarith only [he,sq_nonneg (x-y),sq_nonneg (g y-g x)]

private theorem separation (h : Remote w g) (k : Inner w f)
    (hz : z ∈ annulus w) (hx : |x| ≤ w/8 ∨ 3*w ≤ |x|) :
    spacelike (profileEdge (g+f) x) (plane z) := by
  have hw := h.pos
  rcases hx with hx|hx
  · rw [profileEdge,Pi.add_apply,h.flat _ (by linarith only [hx,hw]),zero_add]
    by_contra he
    exact hz.1.not_gt (inner_shadow hw hx (k.nonneg _) (k.height _) (mem_shadow.mpr he)).1
  have hf : f x = 0 :=
    by_contra fun hf => by linarith only [k.support _ hf,hx,hw]
  rw [profileEdge,Pi.add_apply,hf,add_zero]
  have h₁ := (Complex.abs_re_le_norm z).trans hz.2
  have h₂ := (Complex.abs_im_le_norm z).trans hz.2
  by_cases hu : g x = 0
  · have he : x-z.re ≠ 0 := sub_ne_zero.mpr (fun e => by
      rw [e] at hx
      linarith only [h₁,hx,hw])
    simp only [spacelike,plane,hu]
    linarith only [sq_pos_of_ne_zero he,sq_nonneg z.im]
  exact space_symm (h.project _ h₁ h₂ _ hu)

private theorem margin (h : Remote w g) (k : Inner w f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, (g+f) x ≠ 0 → ∀ z ∈ annulus w,
      δ ≤ Slice.square (profileEdge (g+f) x) (plane z) := by
  obtain ⟨R,_,hR⟩ := (h.toRegular.add k.toRegular).compact
  let A := Icc (-R) R ∩ {x : ℝ | |x| ≤ w/8 ∨ 3*w ≤ |x|}
  have ha : IsCompact A := isCompact_Icc.inter_right
    ((isClosed_le continuous_id.abs continuous_const).union
      (isClosed_le continuous_const continuous_id.abs))
  let t (v : ℝ × ℂ) := Slice.square (profileEdge (g+f) v.1) (plane v.2)
  have hc : Continuous t := by
    let b : ℝ → ℝ := g+f
    have hb : Continuous b := (h.toRegular.add k.toRegular).continuous
    change Continuous (fun v : ℝ × ℂ =>
      (0-v.2.im) * (b v.1-v.2.im) + (v.1-v.2.re)^2)
    fun_prop
  have he : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ A ×ˢ annulus w, δ ≤ t v := by
    rcases (A ×ˢ annulus w).eq_empty_or_nonempty with hn|hn
    · exact ⟨1,one_pos,fun _ hv => (hn ▸ hv : _ ∈ (∅ : Set (ℝ × ℂ))).elim⟩
    obtain ⟨v,hv,hm⟩ := (ha.prod (compact_annulus w)).exists_isMinOn hn hc.continuousOn
    exact ⟨_,separation h k hv.2 hv.1.2,fun _ hv => hm hv⟩
  obtain ⟨δ,hδ,he⟩ := he
  refine ⟨δ,hδ,fun x hx z hz => he (x,z) ⟨⟨?_,?_⟩,hz⟩⟩
  · exact abs_le.mp (le_of_not_ge (fun hb => hx (hR x hb)))
  · apply or_iff_not_imp_left.mpr
    intro hu
    exact le_of_not_ge fun hl => hx (by
      rw [Pi.add_apply,h.flat _ hl,not_not.mp (mt (k.support _) hu),add_zero])

theorem Remote.slice (h : Remote w g) (k : Inner w f) :
    ∃ r : Slice, OnGraph r (g+f) ∧ plane '' annulus w ⊆ r.graph := by
  have hr := h.toRegular.add k.toRegular
  obtain ⟨M,hM⟩ := hr.bounded
  have ht : Slice.TimeBound (range (profileEdge (g+f))) := by
    refine ⟨M/2,?_⟩
    rintro _ ⟨x,rfl⟩
    simp only [profileEdge,time,sub_zero,abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (hM _) two_pos.le
  obtain ⟨δ,hδ,hm⟩ := margin h k
  have hu : Slice.Bound (range (profileEdge (g+f))) (plane '' annulus w) := by
    apply Slice.bound_of_margin one_pos ht (Slice.TimeBound.plane_image _) hδ
    rintro _ ⟨x,rfl⟩ _ ⟨z,hz,rfl⟩
    by_cases he : (g+f) x = 0
    · right
      simp only [Slice.square,profileEdge,time,plane,he]
      linarith only [sq_nonneg z.im,sq_nonneg (x-z.re)]
    exact .inl (hm _ he z hz)
  obtain ⟨r,hg⟩ := ((seam_bound hr).union (Slice.bound_plane _) hu).slice
  exact ⟨r,⟨hr,fun x => hg (.inl ⟨x,rfl⟩)⟩,fun _ hz => hg (.inr hz)⟩

end UniqueCFT.Geometry.Pulse.Short
end
