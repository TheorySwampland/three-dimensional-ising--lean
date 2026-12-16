module

public import UniqueCFT.Entropy.Pulse.Variation.Support
public import UniqueCFT.Entropy.Pulse.Variation.Remainder
public import UniqueCFT.Entropy.Pulse.Variation.Filling
public import UniqueCFT.Entropy.Pulse.Short.AffineRejoin
public import UniqueCFT.Geometry.Pulse.Station.Attach
import Mathlib.Tactic.Linarith

/-! A regular rectangular annulus determines the whole test left
when its inner box is excised. The same finite interval cost controls
both the exterior wedge with a box removed and the union of the
opposite rail and arms with the remainder of the marked body. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation.Window

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord.Algebra Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {S : System H} {w W d : ℝ} {g f : Profile} {A A' B : Set Point}

theorem attach (h : Window d g f A A' B) (hA : Slice.Enclosed A)
    (hw : w ∈ Ioo d (2*d)) :
    ∃ σ : Slice, σ.StableOn A ∧ plane '' closure (Short.box w) ⊆ σ.graph := by
  have h₀ := h.small.pos
  have hm : 4*w ≤ 128*d := by linarith only [hw.2,h₀]
  refine hA.attach (h₀.trans hw.1) ((develop_mono ?_).trans h.inside) h.upper ?_
  · intro z hz
    exact ⟨⟨(neg_le_neg hm).trans_lt hz.1.1,hz.1.2.trans_le hm⟩,hz.2.1,hz.2.2.trans_le hm⟩
  intro x hx
  exact h.remote.flat _ (by linarith only [hx,hm,h₀])

theorem exterior_nonempty (hg : AffineRemote w g) : (opposite g).Nonempty := by
  obtain ⟨σ,ht,he⟩ := hg.slice (Inner.zero hg.pos)
  rw [add_zero] at ht
  let z : ℂ := ⟨0,-w⟩
  have hz : z ∈ Short.annulus w := by
    have h : ‖z‖ = w := by
      refine le_antisymm ((Complex.norm_le_abs_re_add_abs_im z).trans ?_)
        (le_trans ?_ (Complex.abs_im_le_norm z))
      · simp only [z,abs_zero,zero_add,abs_neg,abs_of_pos hg.pos,le_refl]
      simp only [z,abs_neg,abs_of_pos hg.pos,le_refl]
    exact ⟨by linarith only [hg.pos,h],by linarith only [hg.pos,h]⟩
  exact ⟨_,ht.neg (he (mem_image_of_mem _ hz)) (neg_lt_zero.mpr hg.pos)⟩

theorem side_join [TopologicalSpace.SeparableSpace H]
    (h : Window d g f A A' B) (D : CutData S)
    (v : Vacuum Ω) (hr : (spatialGain Ω).Represents Ω)
    (hh : HorizontalRemoval S.net) (hrig : Sweep.PlanarRigid Ω (planeNet S.net))
    (hp : Propagates S.net) (hw : w ∈ Ioo d (2*d)) (hW : W ∈ Ioo (64*d) (128*d))
    (hcore : ClosedOver (S.net.alg (develop (Short.box W \ closure (Short.box w))))
      (Aperture.piece S.net w 0))
    (hfee : chargeAt Ω (S.net.alg (opposite g)) (S.net.alg (develop (Short.box W))).commutant
      (Aperture.piece S.net w 0) ≠ ⊤)
    (hc : Cyclic (S.net.alg (develop (Short.box W \ closure (Short.box w)))) Ω)
    (hq : Cyclic (Aperture.piece S.net w 0) Ω)
    (ht : (spatialGain Ω).test (Aperture.piece S.net w 0))
    (hi : join (S.net.alg (develop (Short.box W \ closure (Short.box w))))
      (Aperture.piece S.net w 0) = S.net.alg (develop (Short.box W)))
    (ho : join (Aperture.piece S.net w 0) (S.net.alg (A ∩ Short.outside w)) = S.net.alg A)
    (hj : join (S.net.alg A) (S.net.alg B) = S.net.cut g) :
    join (S.net.alg B) (S.net.alg (A ∩ Short.outside w)) = S.net.alg (leftover w g) := by
  have hg := (h.shrink hw).1
  let Q := Aperture.piece S.net w 0
  let C := S.net.alg (develop (Short.box W \ closure (Short.box w)))
  let Y := S.net.alg (leftover w g)
  have ha : Apart Q Y := Aperture.disjoint hh (Small.zero hg.pos) _
  have eq (X : VonNeumannAlgebra H) (hl : C ≤ X) (hu : X ≤ Y)
      (he : join Q X = S.net.cut g) : X = PulseWord.Algebra.cap (S.net.alg (opposite g)) Q := by
    have hx := ha.symm.mono hu le_rfl
    have hf : chargeAt Ω (PulseWord.Algebra.cap X Q) (PulseWord.Algebra.cap C Q) Q ≠ ⊤ := by
      change chargeAt Ω (join X Q).commutant (join C Q).commutant Q ≠ ⊤
      rw [join_comm X,he,D.dual hg.continuous hg.subquadratic]
      change join C Q = _ at hi
      rwa [hi]
    have hcl := v.chain.transport v.dual hr hl hx hc hq ht hcore hf
    apply Gain.recover hcl
    rw [join_comm,he,← D.dual hg.continuous hg.subquadratic,
      VonNeumannAlgebra.commutant_commutant]
  have hrest : S.net.alg (A ∩ Short.outside w) ≤ Y :=
    S.net.mono (inter_subset_inter h.upper Subset.rfl)
  have hc' : C ≤ S.net.alg (A ∩ Short.outside w) := S.net.mono (h.core_le hw hW)
  refine (eq _ (hc'.trans (le_join_right _ _))
    (join_le.mpr ⟨S.net.mono (h.smaller hw),hrest⟩) ?_).trans
    (eq _ (hc'.trans hrest) le_rfl ?_).symm
  · rw [join_comm (S.net.alg B),← join_assoc]
    exact (congrArg (fun X => join X (S.net.alg B)) ho).trans hj
  simpa only [add_zero] using Aperture.affine_rejoin D hh hrig hp hg (Small.zero hg.pos)

end UniqueCFT.Entropy.Pulse.Variation.Window
end
