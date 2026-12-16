module

public import UniqueCFT.Analysis.Rigidity.Velocity.FaceGradient
public import UniqueCFT.Analysis.Rigidity.Velocity.RefineBody
public import UniqueCFT.Analysis.Rigidity.Velocity.SharedProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On small balls staying a fixed relative distance from the
origin the balanced directions live near a proper subspace. In
fact every refined center velocity is almost tangent to this space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Face

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Submodule ℝ E} {u x : E} {S T : Set E}
    {δ η ε θ C r κ : ℝ} {F : E → ℝ}

theorem Tests.refined (h : Tests (gradients F S) N δ η) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hη : 0 ≤ η) (hs : S ⊆ T) (hx : S ⊆ closedBall x r)
    (hu : u ∈ refine T C 1 (body F C) x) :
    δ*‖N.starProjection u‖ ≤ C*r + η*‖u‖ := by
  apply h.gradient_control (mul_nonneg hC hr) hη
  intro y hy
  obtain ⟨v,hv,hl⟩ := hu.2 y (hs hy)
  have he : ‖v-u‖ ≤ C*r := hl.2.trans (mul_le_mul_of_nonneg_left
    (by rw [← dist_eq_norm]; exact mem_closedBall.mp (hx hy)) hC)
  exact (body_error (show v ∈ body F C y from hv) he).2.2

omit [FiniteDimensional ℝ E] in
theorem body_norm (hu : u ∈ body F C x) (hx : x ≠ 0) : ‖x‖ ≤ ‖u‖ := by
  refine (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hx)).mp ?_
  rw [← sq]
  exact hu.2.1.trans (real_inner_le_norm _ _)

theorem Tests.small (h : Tests (gradients F S) N δ (θ*δ/2))
    (hC : 0 ≤ C) (hr : 0 ≤ r) (ht : 0 < θ) (hk : 0 < δ)
    (hb : C*r ≤ θ*δ/2*‖x‖) (hs : S ⊆ T) (hx : S ⊆ closedBall x r) (hne : x ≠ 0)
    (hu : u ∈ refine T C 1 (body F C) x) :
    ‖N.starProjection u‖ ≤ θ*‖u‖ := by
  have hd : 0 < θ*δ/2 := by positivity
  have he := h.refined hC hr hd.le hs hx hu
  apply (mul_le_mul_iff_right₀ hk).mp
  linarith only [he,hb,mul_le_mul_of_nonneg_left (body_norm hu.1 hne) hd.le]

theorem proper_ball (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∃ κ > (0:ℝ),
      let T := closedBall (0:E) R
      (∀ x ∈ T, (refine T C 1 (body F C) x).Nonempty) ∧
      ∀ x ∈ T, x ≠ 0 → ∀ r ≥ (0:ℝ), C*r ≤ θ*κ/2*‖x‖ →
        ∀ S ⊆ T, S ⊆ closedBall x r →
          ∃ δ ∈ Ioc κ 1, ∃ N : Submodule ℝ E, N ≠ ⊤ ∧ ∃ w ∈ Nᗮ, ‖w‖ ≤ 1 ∧
            Outer (gradients F S) N w δ ε ∧ Tests (gradients F S) N δ (θ*δ/2) ∧
            ∀ u ∈ refine T C 1 (body F C) x, ‖N.starProjection u‖ ≤ θ*‖u‖ := by
  obtain ⟨κ,hκ,h⟩ := gradient_split F hε (b := fun d => θ*d/2) (fun d hd => by positivity)
  obtain ⟨C,hC,R,hR,htg⟩ := refine_body hF hz hn 1
  refine ⟨C,hC,R,hR,κ,hκ,htg,fun x hx hx' r hr hb S hs hs' => ?_⟩
  obtain ⟨δ,hδ,N,w,hw,he,ho,hg⟩ := h S
  have hb' : C*r ≤ θ*δ/2*‖x‖ := hb.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ.1.le ht.le)
      (by norm_num)) (norm_nonneg _))
  have hh := fun u hu => hg.small (zero_le_one.trans hC) hr ht (hκ.trans hδ.1)
    hb' hs hs' hx' (u := u) hu
  refine ⟨δ,hδ,N,?_,w,hw,he,ho,hg,hh⟩
  obtain ⟨u,hu⟩ := htg x hx
  intro htop
  have hl := hh u hu
  rw [Submodule.starProjection_eq_self_iff.mpr (show u ∈ N by rw [htop]; exact Submodule.mem_top)] at hl
  exact (mul_lt_of_lt_one_left ((norm_pos_iff.mpr hx').trans_le (body_norm hu.1 hx')) ht').not_ge hl

end UniqueCFT.Rigidity.Velocity.Face
end
