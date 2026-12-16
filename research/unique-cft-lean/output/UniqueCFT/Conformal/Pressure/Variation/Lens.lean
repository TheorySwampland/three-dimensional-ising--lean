module

public import UniqueCFT.Conformal.Pressure.Variation.LensMap
public import UniqueCFT.Conformal.Pressure.Budget.Swap
public import UniqueCFT.Entropy.Pulse.Variation.Zoom
public import UniqueCFT.Entropy.Pulse.Reversal.Arc
public import UniqueCFT.Entropy.Pulse.Mount
import Mathlib.Tactic.Ring

/-! The common physical coordinates of a local step use only
vacuum symmetries. The lower zoom reverses time once. Pulling each
outer placement back to these coordinates gives exactly the same
image of every algebra in the initial disk frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Pressure
open UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {R h τ k t : ℝ} (K : Kinematics G) (hΩ : ‖G.vacuum‖ = 1)
    (V : RailMotion G.net G.vacuum R)

def upperZoomMap (x c : ℝ) (ht : 0 < t) :
    LensMap G (zoom R true x c t) := by
  let M := K.weyl.vertical (-c) * (K.weyl.op (-x) 0 * V.op)
  let B := boostAt G.vacuum (G.net.cut 0) t
  have hv : B G.vacuum = G.vacuum := by
    rw [show B = _ from boostAt_eq G.base t]
    exact UniqueCFT.Modular.unitary_vacuum G.base.1 G.base.2 _
  have hm : M G.vacuum = G.vacuum := by
    simp only [M,LinearIsometryEquiv.coe_mul,Function.comp_apply,V.fixes,
      K.vacuum_weyl,K.vacuum_vertical]
  refine LensMap.unitary G hΩ (B * M)
    (by rw [LinearIsometryEquiv.coe_mul,Function.comp_apply,hm,hv]) ?_
  intro U ho
  have h₁ := isOpen_railFrame R ho
  have h₂ := open_weylMove (-x) 0 h₁
  have h₃ : IsOpen (nullMove 0 0 (-c) '' (weylMove (-x) 0 '' (railFrame R '' U))) := by
    have he (A : Set Point) : nullMove 0 0 (-c) '' A = nullMove 0 0 c ⁻¹' A := by
      ext p
      constructor
      · rintro ⟨q,hq,rfl⟩
        simpa [nullMove] using hq
      · intro hp
        exact ⟨_,hp,by simp [nullMove]⟩
    rw [he]
    exact h₂.preimage (vertical_continuous _)
  unfold B M
  rw [conjugate_mul,conjugate_mul,conjugate_mul,V.image _ ho,K.weyl_image _ _ _ h₁,
    K.vertical_image _ _ h₂,K.boost_image _ ht _ h₃,image_image,image_image,image_image]
  have he (p : Point) : boost t (nullMove 0 0 (-c) (weylMove (-x) 0 (railFrame R p))) =
      zoom R true x c t p := by simp [nullMove,weylMove,zoom,railFrame,sub_eq_add_neg]
  simp only [he]

def zoomMap (i : Bool) (x c : ℝ) (ht : 0 < t) : LensMap G (zoom R i x c t) := by
  cases i
  · have ho : IsOpenMap reflect := by
      intro U hu
      rw [show reflect '' U = reflect ⁻¹' U from by
        ext p
        exact ⟨by rintro ⟨q,hq,rfl⟩; rwa [mem_preimage,reflect_twice],
          fun hp => ⟨_,hp,reflect_twice p⟩⟩]
      exact hu.preimage continuous_reflect
    refine ((upperZoomMap K hΩ V x (c+2*R) ht).comp
      (LensMap.mirror G hΩ (Budget.reflection K)) ho).change ?_
    funext p
    simp only [Function.comp_apply,zoom,reflect,orient_true,orient_false]
    apply congrArg (boost t)
    simp only [Prod.mk.injEq,true_and]
    ring
  · exact upperZoomMap K hΩ V x c ht

def diskPosition (R h τ k : ℝ) (l : Path) : Point ≃ₜ Point :=
  (pathFrame h τ k true l).trans (railEquiv R)

def returnMap (u : Frames G.net G.vacuum h τ k) (l : Path) :
    LensMap G (diskPosition R h τ k l).symm := by
  let m := V.op * u.op l
  have hm : m G.vacuum = G.vacuum := DiskSeam.fixes V u l
  have hi : m⁻¹ G.vacuum = G.vacuum :=
    (congrArg (m⁻¹ : Motion H) hm).symm.trans (m.symm_apply_apply _)
  refine LensMap.unitary G hΩ m⁻¹ hi ?_
  intro U hu
  let e := diskPosition R h τ k l
  have he (A : Set Point) (ho : IsOpen A) :
      G.net.alg (e '' A) = conjugate m (G.net.alg A) := by
    rw [show e '' A = railFrame R '' (transport h τ k l '' A) from (image_comp (railFrame R) (transport h τ k l) A)]
    exact V.placed_eq u l ho
  have hU : e '' (e.symm '' U) = U := by
    rw [image_image]
    simp
  have h := he _ (e.symm.isOpenMap U hu)
  rw [hU] at h
  rw [h,conjugate_inv]

def lensMap (u : Frames G.net G.vacuum h τ k) (l : Path)
    (i : Bool) (x c : ℝ) (ht : 0 < t) : LensMap G (lens R h τ k l i x c t) :=
  (zoomMap K hΩ V i x c ht).comp (returnMap hΩ V u l)
    (diskPosition R h τ k l).symm.isOpenMap

theorem lensMap_place (u : Frames G.net G.vacuum h τ k) (l : Path)
    (i : Bool) (x c : ℝ) (ht : 0 < t) (A : VonNeumannAlgebra H) :
    (lensMap K hΩ V u l i x c ht).map (conjugate (V.op * u.op l) A) =
      (zoomMap K hΩ V i x c ht).map A := by
  change (zoomMap K hΩ V i x c ht).map
    (conjugate (V.op * u.op l)⁻¹ (conjugate (V.op * u.op l) A)) = _
  rw [conjugate_inv]

end UniqueCFT.Entropy.Pulse.Variation
end
