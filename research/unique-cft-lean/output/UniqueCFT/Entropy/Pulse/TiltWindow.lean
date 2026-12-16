module

public import UniqueCFT.Geometry.Pulse.TiltWindow
public import UniqueCFT.Entropy.Pulse.SeamWindow
import Mathlib.Tactic.Linarith

/-! Local seam windows. The test graph uses the first enlargement of
the thin strip. A different graph on the second enlargement controls
the entire surrounding annulus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {N : Net H} {a L : ℝ} {s : Rails a L} {F : Point ≃ₜ Point}

variable {b c r d M t : ℝ}

theorem tiltWindow_exists (hs : s.Guarded) (hr : 0 < r) (hd : ∀ x, d ≤ s.g x)
    (hv : s.WindowScale d r t M) :
    Nonempty (SeamWindow s (tilt hr d) b c (s.strip b c d r (2*t))) := by
  let edge := fun x => (tilt hr d).symm (0,x,s.g x)
  have hc : Continuous edge := (tilt hr d).symm.continuous.comp
    (show Continuous (fun x => ((0:ℝ),x,s.g x)) by have h := s.g_cont; fun_prop)
  have hg : edge '' Icc b c ⊆ develop (s.strip b c d r t) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hv.projection hr hd hx
  have ho := s.open_strip b c d r t
  obtain ⟨K,hK,hk,hi,hp⟩ := interior_development ho (isCompact_Icc.image hc) hg
  obtain ⟨D,hD,hDA⟩ := (show TypeI.Inside K (s.strip b c d r t) from ⟨hK,hk,hi⟩).intermediate ho
  have ht : t < 2*t := by linarith only [hv.pos]
  have h₀ := hDA.sub.trans (subset_closure.trans (s.strip_nested b c d r ht))
  have h₂ := s.open_strip b c d r (2*t)
  obtain ⟨f,hf,he⟩ := hs.fit_first hr hd hv.height h₂ hDA.compact h₀
    (fun x z hz y hy => hv.nearby (u := t) hr hd ht.le (by linarith) x z hz y
      (subset_closure (hDA.sub hy)))
  have hk' := compact_develop hDA.compact
  obtain ⟨W,hw,hw',hW,hg⟩ := interior_development h₂ (hk'.union (f.compact_causal hk'))
    (union_subset (develop_mono h₀) he)
  have h₁ : closure D ⊆ W := by
    intro z hz
    have hz' : plane z ∈ develop (closure D) := by
      change z ∈ plane ⁻¹' develop (closure D)
      rwa [plane_develop]
    rw [← plane_develop W]
    exact hg (Or.inl hz')
  exact ⟨⟨K,D,W,f,hD,⟨hDA.isOpen,hDA.compact,h₁⟩,⟨hw,hw',hW⟩,
    fun x hx => hp ⟨x,hx,rfl⟩,hf,fun _ h => hg (Or.inr h)⟩⟩

theorem tiltWindow_outer (hs : s.Guarded) (hr : 0 < r) (hd : ∀ x, d ≤ s.g x)
    (hv : s.WindowScale d r t M) {U : Set Point}
    (hu : tilt hr d '' develop (s.strip b c d r (4*t)) ⊆ U) :
    ∃ f : Slice, (tilt hr d).symm '' s.firstEdge ⊆ f.graph ∧
      ∀ z ∈ s.strip b c d r (2*t), ∀ q ∈ f.graph, ¬ spacelike (plane z) q → tilt hr d q ∈ U := by
  have ht : 2*t < 4*t := by linarith only [hv.pos]
  have h₀ := s.strip_nested b c d r ht
  obtain ⟨f,hf,he⟩ := hs.fit_first hr hd hv.height (s.open_strip b c d r (4*t))
    (s.compact_strip b c d hr (2*t)) h₀
    (hv.nearby hr hd (by linarith only [hv.pos]) (by linarith only [hv.pos]))
  refine ⟨f,hf,fun z hz q hq hn => hu (mem_image_of_mem _ (he ⟨hq,plane z,?_,hn⟩))⟩
  change z ∈ plane ⁻¹' develop (closure (s.strip b c d r (2*t)))
  rw [plane_develop]
  exact subset_closure hz

end UniqueCFT.Entropy.Pulse
end
