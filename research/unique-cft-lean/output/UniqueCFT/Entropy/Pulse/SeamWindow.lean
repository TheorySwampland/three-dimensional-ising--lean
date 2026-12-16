module

public import UniqueCFT.Geometry.Pulse.SeamSlice
public import UniqueCFT.Entropy.TypeI.Annulus
public import UniqueCFT.Entropy.Planar.Development

/-!
# Nested test windows on the plane of a seam

The inner window captures the changed part of the seam. After a
compact widening, the adapted graph and its compact causal shadow
determine the outer test window. No choice of an intermediate factor
enters this geometric step.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set

variable {a L b c r d : ℝ} {s : Rails a L} {F : Point ≃ₜ Point} {A : Set ℂ}

structure SeamWindow (s : Rails a L) (F : Point ≃ₜ Point) (b c : ℝ) (A : Set ℂ) where
  hole : Set ℂ
  inner : Set ℂ
  test : Set ℂ
  slice : Slice
  first : TypeI.Inside hole inner
  second : TypeI.Inside inner test
  third : TypeI.Inside test A
  projection : ∀ x ∈ Icc b c, F.symm (0,x,s.g x) ∈ develop hole
  edge : F.symm '' s.firstEdge ⊆ slice.graph
  causal : {q ∈ slice.graph | ∃ p ∈ develop (closure inner), ¬spacelike p q} ⊆ develop test

theorem compact_develop {D : Set ℂ} (hk : IsCompact D) : IsCompact (develop D) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_develop hk.isClosed)
    (bounded_develop hk.isBounded)

theorem seamWindow (hs : s.Guarded) (hr : 0 < r) (ho : IsOpen A)
    (he : (seamFrame a hr d).symm '' s.firstEdge ⊆ develop A) :
    Nonempty (SeamWindow s (seamFrame a hr d) b c A) := by
  let F := seamFrame a hr d
  let edge := fun x => F.symm (0,x,s.g x)
  have hc : Continuous edge := F.symm.continuous.comp (show Continuous (fun x => ((0:ℝ),x,s.g x)) by have h := s.g_cont; fun_prop)
  have hg : edge '' Icc b c ⊆ develop A := by
    rintro _ ⟨x,_,rfl⟩
    exact he ⟨_,⟨x,rfl⟩,rfl⟩
  obtain ⟨K,hK,hk,hi,hp⟩ := interior_development ho (isCompact_Icc.image hc) hg
  obtain ⟨D,hD,hDA⟩ := (show TypeI.Inside K A from ⟨hK,hk,hi⟩).intermediate ho
  have hd := compact_develop hDA.compact
  have h₁ : develop (closure D) ⊆ develop A := develop_mono hDA.sub
  obtain ⟨f,hf,ht⟩ := hs.fit hr d ho he hd h₁
  obtain ⟨W,hw,hw',hW,hv⟩ := interior_development ho (hd.union (f.compact_causal hd))
    (union_subset h₁ ht)
  have h₂ : closure D ⊆ W := by
    intro z hz
    have hz' : plane z ∈ develop (closure D) := by
      change z ∈ plane ⁻¹' develop (closure D)
      rwa [plane_develop]
    change z ∈ W
    rw [← plane_develop W]
    exact hv (Or.inl hz')
  exact ⟨⟨K,D,W,f,hD,⟨hDA.isOpen,hDA.compact,h₂⟩,⟨hw,hw',hW⟩,
    fun x hx => hp ⟨x,hx,rfl⟩,hf,fun _ h => hv (Or.inr h)⟩⟩

end UniqueCFT.Entropy.Pulse
end
