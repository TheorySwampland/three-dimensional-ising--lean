module

public import UniqueCFT.Conformal.Pressure.NotchRegular
public import UniqueCFT.Conformal.Modular.Table.Translation
public import UniqueCFT.Entropy.Pulse.NotchActual
public import UniqueCFT.Entropy.Pulse.NotchSwap
public import UniqueCFT.Entropy.Pulse.CappedTransfer
import Mathlib.Tactic.Linarith

/-! Capped duality by actual interval lifts. The opening is chosen
after fixing the two profiles. No simultaneous regularity of
uncountably many planar shapes is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Capped

open UniqueCFT.Geometry Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra Set
open UniqueCFT.Modular.Table (translation translate_eq)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {S : Wedge.System H} {Ω : H}
    {R a L h τ k β : ℝ} {i j : Rails a L}

/-- The planar inputs do not depend on the marked path or its length. -/
structure PlatformData (D : CutData S) (Ω : H) : Prop extends PlaneData S Ω where
  outer : UniqueCFT.Entropy.Notch.Outer (planeNet S.net)
  reflection : Nonempty (UniqueCFT.Entropy.Pulse.Reflection S.net Ω)
  translate : ∀ a : ℝ, ∃ u : Motion H, u Ω = Ω ∧
    ∀ U, IsOpen U → conjugate u (S.net.alg U) =
      conjugate (translation D.translation (a,0,a)) (S.net.alg U)

namespace PlatformData

variable {D : CutData S} (p : PlatformData D Ω)

include p in
theorem upper (hβ : 0 < β) (hi : i.Guarded) (hm : Layer.Margin i β)
    (he : i.k = j.k) (hs : Layer.Single L β i.g j.g) : Nonempty (Notch S.net Ω i j true) := by
  obtain ⟨w⟩ := notch_interval hβ hm he hs
  obtain ⟨s⟩ := w.scale
  obtain ⟨o,ho⟩ := exists_regular_notch p.outer D.covariant s
  exact p.toPlaneData.opening D o hi ho

include p in
theorem lower (hβ : 0 < β) (hi : i.Guarded) (hm : Layer.Margin i β)
    (he : i.g = j.g) (hs : Layer.Single L β (Layer.lower i) (Layer.lower j)) :
    Nonempty (Notch S.net Ω i j false) := by
  have hk : i.swap.k = j.swap.k := by rw [i.swap_k,j.swap_k,he]
  obtain ⟨n⟩ := p.upper hβ hi.swap (Layer.Margin.swap hm) hk hs
  obtain ⟨hJ⟩ := p.reflection
  obtain ⟨u,hu,hm⟩ := p.translate a
  exact ⟨n.swap p.unit hJ u hu
    (fun _ ho => (hm _ ho).trans (translate_eq D.covariant _ _))⟩

include p in
theorem openings (hβ : 0 < β) (hi : i.Guarded) (hm : Layer.Margin i β)
    (hl : Layer.SingleLift i j β) :
    i ≤ j ∧ ∃ side, Unchanged i j side ∧ Nonempty (Notch S.net Ω i j side) := by
  rcases hl with ⟨he,hs⟩ | ⟨he,hs⟩
  · exact ⟨⟨hs.mono,he.symm.le⟩,true,he,p.upper hβ hi hm he hs⟩
  refine ⟨⟨he.le,fun x => ?_⟩,false,he,p.lower hβ hi hm he hs⟩
  have hv : a-i.k x ≤ a-j.k x := hs.mono x
  linarith only [hv]

variable (d : RailSchedule S.net Ω R) (v : Vacuum Ω)
    (hr : (spatialGain Ω).Represents Ω) (hseam : CapSeams S.net (2*R) L)
    (hflat : (planeNet S.net (Sweep.tube R 0 L)).commutant ≤
      planeNet S.net (closure (Sweep.tube R 0 L))ᶜ)

include p d v hr hseam hflat

theorem transfer : Layer.Transfer (fun i : Rails (2*R) L =>
    (S.net.alg i.capped).commutant = exterior S.net i) where
  flat := capped_flat_of_tube D p.horizontal hflat
  retreat := by
    intro i j hi hj hji he hx
    rcases he with h | h
    · exact retreat d D hseam v hr hi hj hji (side := false) h hx
    · exact retreat d D hseam v hr hi hj hji (side := true) h hx
  lift := by
    intro i j β hβ hi hj hm hn hu hx
    refine hu.induction (P := fun t : Rails (2*R) L =>
      (S.net.alg t.capped).commutant = exterior S.net t) hβ hi hj hm hn hx ?_
    intro u t h₁ h₂ h₃ _ h₄ he
    obtain ⟨ht,side,hf,⟨n⟩⟩ := p.openings hβ h₁ h₃ h₄
    exact lift d D hseam v hr h₁ h₂ ht hf n he

theorem duality {t : Rails (2*R) L} (ht : t.Guarded) :
    (S.net.alg t.capped).commutant = exterior S.net t :=
  (p.transfer d v hr hseam hflat).all ht

omit hseam hflat in
theorem tube (s : Speed R h τ k) (hp : s.Propagates S.net)
    (hs : ∀ L, CapSeams S.net (2*R) L)
    (hf : ∀ w : Path, Path.Straight w →
      (planeNet S.net (Sweep.tube R 0 (duration h w))).commutant ≤
        planeNet S.net (closure (Sweep.tube R 0 (duration h w)))ᶜ) :
    TubeDuality S.net s := by
  intro w hw
  have he : wholeTube S.net R h τ k w = S.net.alg (s.rails hw).capped := by
    refine le_antisymm (s.whole_le_capped S.net hw) ?_
    have ht := hp hw
    rw [alg_union S.net (isOpen_railFrame _ (isOpen_disk _))
      (isOpen_railFrame _ (isOpen_pathArm _ _ _ _ _ _))] at ht
    exact ht
  rw [he]
  exact p.duality d v hr (hs _) (hf w hw) (s.guarded hw)

end PlatformData
end UniqueCFT.Entropy.Pulse.Capped
end
