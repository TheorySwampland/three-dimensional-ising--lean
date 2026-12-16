module

public import UniqueCFT.Entropy.Pulse.SeamTest
public import UniqueCFT.Entropy.Pulse.FlatSeam
import Mathlib.Tactic.Linarith

/-!
# The open annulus outside the projected compact seam

Propagation on the common graph covers every point of the inward
wedge spacelike to the compact part of the first seam. On a tilted
plane this supplies the annulus around any window containing the
projection of that compact part.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {N : Net H} {a L : ℝ} {s : Rails a L} {F : Point ≃ₜ Point}

variable {b c : ℝ}

/-- A horizontal-plane version in any chart preserving inclusions
of local algebras. -/
theorem Pushes.from_plane (h : Pushes N F) (hp : Propagates N)
    {A : Set ℂ} (ho : IsOpen A) {T : VonNeumannAlgebra H}
    (he : ∀ z ∈ A, F (plane z) ∈ N.localRegion T) :
    N.alg (F '' develop A) ≤ T := by
  let f : Slice := ⟨fun _ => 0,0,zero_lt_one,LipschitzWith.const _⟩
  have hv := (N.isOpen_localRegion T).preimage F.continuous
  have hi : N.alg (develop A) ≤ N.alg (F ⁻¹' N.localRegion T) := by
    apply hp f _ _ (isOpen_develop ho) hv
    intro p hpa q hq hn
    have ht : 0 = (q.2.2-q.1)/2 := hq
    have heq : plane (position q) = q := by
      apply Prod.ext
      · change (q.1+q.2.2)/2 = q.1
        linarith only [ht]
      refine Prod.ext ?_ ?_
      · rfl
      change (q.1+q.2.2)/2 = q.2.2
      linarith only [ht]
    have hx : position q ∈ A := hpa (mem_shadow.mpr (by rwa [heq]))
    have hy := he _ hx
    rwa [heq] at hy
  refine (h _ _ (isOpen_develop ho) hv hi).trans
    ((N.mono ?_).trans (N.localRegion_le _))
  exact image_preimage_subset _ _

theorem Propagates.off_seam (h : Propagates N) (hh : HorizontalRemoval N)
    (hs : s.Guarded) (hf : ∀ y, y ∉ Icc b c → s.g y = 0)
    {p : Point} (hp : p ∈ s.lowerInterior)
    (he : ∀ x ∈ Icc b c, spacelike p (0,x,s.g x)) :
    p ∈ N.localRegion (N.alg (s.channel ∪ s.upper)) := by
  let T := N.alg (s.channel ∪ s.upper)
  obtain ⟨f,hg⟩ := hs.exists_slice
  have ho := f.open_causal (N.isOpen_localRegion T)
  refine ⟨_,ho,?_,(h f _ _ ho (N.isOpen_localRegion T)
    (fun _ hu => hu)).trans (N.localRegion_le T)⟩
  intro q hq hn
  have hv := Rails.below_of_causal hg hq hp hn
  rcases lt_trichotomy q.1 0 with h₁ | h₁ | h₁
  · exact ⟨_,s.open_upper,Rails.graph_upper hg hq h₁,N.mono subset_union_right⟩
  · have hq' := Rails.graph_at_upper hg hq h₁
    have hx : q.2.1 ∉ Icc b c := fun hx => hn (by simpa only [← hq'] using he q.2.1 hx)
    obtain ⟨A,hA,hz,ht⟩ := Rails.flat_upper hs hf hx
    have hq'' : q = plane ⟨q.2.1,0⟩ := by rw [hf _ hx] at hq'; exact hq'
    exact hq''.symm ▸ hh.full hA (s.open_channel.union s.open_upper) ht hz
  exact ⟨_,s.open_channel,Rails.graph_channel hg hq ⟨h₁,hv⟩,N.mono subset_union_left⟩

theorem Pushes.annulus (h : Pushes N F) (hF : ∀ p q, spacelike (F p) (F q) ↔ spacelike p q)
    (hp : Propagates N) (hh : HorizontalRemoval N) (hs : s.Guarded)
    (hf : ∀ y, y ∉ Icc b c → s.g y = 0) {A K : Set ℂ} (ho : IsOpen A)
    (ha : F '' develop A ⊆ s.lowerInterior)
    (he : ∀ x ∈ Icc b c, F.symm (0,x,s.g x) ∈ develop K) :
    N.alg (F '' develop (A \ closure K)) ≤ N.alg (s.channel ∪ s.upper) := by
  apply h.from_plane hp (ho.sdiff isClosed_closure)
  rintro z ⟨hz,hn⟩
  have hv : plane z ∈ develop A := by
    change z ∈ plane ⁻¹' develop A
    rwa [plane_develop]
  refine hp.off_seam hh hs hf (ha (mem_image_of_mem F hv)) ?_
  intro x hx
  have h₁ : spacelike (F.symm (0,x,s.g x)) (plane z) :=
    of_not_not fun h' => hn (subset_closure (he x hx (mem_shadow.mpr h')))
  have h₂ := (hF _ _).mpr (space_symm h₁)
  rwa [F.apply_symm_apply] at h₂

end UniqueCFT.Entropy.Pulse
end
