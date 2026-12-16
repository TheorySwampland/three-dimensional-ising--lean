module

public import UniqueCFT.Conformal.Pressure.AffineGeneration
public import UniqueCFT.Entropy.Pulse.Short.AffineRejoin
import Mathlib.Tactic.Linarith

/-! Localization of both wedges at an annulus. A graph which is
horizontal on the annulus divides all tests into a bounded disk and
tests available in the outer algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Aperture

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra Set Metric
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {G : Ground H} {K : Kinematics G} {w d v : ℝ} {g f : Profile}

private theorem shell {σ : Slice} (hw : 0 < w)
    (hd : 3*w/2 ≤ d) (hv : d < v) (hv' : v ≤ 2*w)
    (ha : plane '' Geometry.Pulse.Short.annulus w ⊆ σ.graph)
    {q : Point} (hq : q ∈ σ.graph) :
    q ∈ develop (ball 0 v) ∨ q ∈ develop (closedBall 0 d)ᶜ := by
  apply or_iff_not_imp_left.mpr
  intro hn y hy h
  obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬ shadow q ⊆ ball 0 v from hn)
  rw [mem_ball,dist_zero_right,not_lt] at hx'
  rw [mem_closedBall,dist_zero_right] at h
  have hc : IsPreconnected (shadow q) := (convex_closedBall _ _).isPreconnected
  obtain ⟨z,hz,he⟩ := hc.intermediate_value hy hx continuous_norm.continuousOn
    (show d ∈ Icc ‖y‖ ‖x‖ from ⟨h,hv.le.trans hx'⟩)
  have hm : z ∈ Geometry.Pulse.Short.annulus w :=
    ⟨by linarith only [hw,hd,he],by linarith only [he,hv,hv']⟩
  have heq : q = plane z := of_not_not fun hne =>
    mem_shadow.mp hz (σ.separate hq (ha (mem_image_of_mem _ hm)) hne)
  rw [heq] at hx
  have hzx : ‖x‖ = d := by
    have hh : x = z := by simpa [shadow] using hx
    exact hh.symm ▸ he
  exact hv.not_ge (hx'.trans_eq hzx)

private theorem outside_shell (hw : 0 < w) (hd : 3*w/2 ≤ d) :
    develop (closedBall 0 d)ᶜ ⊆ Geometry.Pulse.Short.outside w := by
  apply develop_mono (compl_subset_compl.mpr ?_)
  rw [box_closed hw]
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  apply le_trans _ hd
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),Complex.sq_norm,Complex.normSq_apply]
  have hr := pow_le_pow_left₀ (abs_nonneg _) hz.1 2
  rw [sq_abs] at hr
  linarith only [hr,pow_le_pow_left₀ hz.2.1 hz.2.2 2,sq_nonneg w]

private theorem screen {σ : Slice} {U : Set Point} {T : VonNeumannAlgebra H}
    (hp : Propagates N) (hl : Local N.alg) (hw : 0 < w)
    (hd : 3*w/2 ≤ d) (hv : d < v) (hv' : v ≤ 2*w)
    (ha : plane '' Geometry.Pulse.Short.annulus w ⊆ σ.graph)
    (ho : IsOpen U) (hs : σ.StableOn U)
    (ht : N.alg (U ∩ Geometry.Pulse.Short.outside w) ≤ T) :
    N.alg U ≤ join (N.alg (develop (ball 0 v)))
      (meet (N.alg (develop (ball 0 d))).commutant T) := by
  refine (hp σ _ _ ho (N.isOpen_localRegion _) ?_).trans (N.localRegion_le _)
  intro p h q hq hn
  rcases shell hw hd hv hv' ha hq with hi|he
  · exact ⟨_,isOpen_develop isOpen_ball,hi,le_join_left _ _⟩
  have hu : IsOpen (U ∩ develop (closedBall (0:ℂ) d)ᶜ) :=
    ho.inter (isOpen_develop isClosed_closedBall.isOpen_compl)
  refine ⟨_,hu,⟨hs p h q hq hn,he⟩,(le_meet.mpr ⟨?_,
    (N.mono (inter_subset_inter Subset.rfl (outside_shell hw hd))).trans ht⟩).trans
      (le_join_right _ _)⟩
  exact hl _ _ (isOpen_develop isOpen_ball) hu fun _ hh _ hg =>
    spacelike_develop (disjoint_compl_right.mono_left ball_subset_closedBall) hh hg.2

theorem affine_screen (hh : HorizontalRemoval G.net) (D : CutData K.system)
    (hp : Propagates G.net) (h : AffineRemote w g) (k : Small w f)
    (hd : 3*w/2 ≤ d) (hv : d < v) (hv' : v ≤ 2*w) :
    G.net.alg univ ≤ join (G.net.alg (develop (ball 0 v)))
      (meet (G.net.alg (develop (ball 0 d))).commutant
        (join (G.net.alg (opposite (g+f))) (G.net.alg (leftover w g)))) := by
  obtain ⟨σ,hs,ha⟩ := h.slice (Inner.zero h.pos)
  rw [add_zero] at hs
  refine (hh.generate_pair D h.continuous h.subquadratic).trans (join_le.mpr ⟨?_,?_⟩)
  · exact screen hp G.locality h.pos hd hv hv' ha (isOpen_region _)
      (fun _ hu _ hq hn => hs.pos hq (hs.above hq hu hn)) (le_join_right _ _)
  · refine screen hp G.locality h.pos hd hv hv' ha (isOpen_opposite _)
      (fun _ hu _ hq hn => hs.neg hq (hs.below hq hu hn)) ?_
    have hi : opposite g ∩ Geometry.Pulse.Short.outside w ⊆ opposite (g+f) :=
      fun _ hu => region_anti (neg_le_neg (show g ≤ g+f from
        le_add_of_nonneg_right k.nonneg)) hu.1
    exact (G.net.mono hi).trans (le_join_left _ _)

end UniqueCFT.Entropy.Pulse.Aperture
end
