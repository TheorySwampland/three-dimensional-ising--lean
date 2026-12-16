module

public import UniqueCFT.Geometry.ArcEndpoint
import Mathlib.Tactic.Linarith

/-! The ordered normal graph of the four sections. The chord estimates
compare every pair of its points, even when the two lie on different
sides of a curvature jump. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.FourArc

open Set Real

def contactArc (p u v : Plane) (s : ℝ) : Set (Plane × Plane) :=
  {z | z.1 ∈ arcSection p u v s ∧ Up z.2 ∧ z.1 = arcEnd p u z.2 s}

def contacts (R r a : ℝ) :=
  contactArc (p₀ R r a) (n₀ a) (n₁ a) r ∪
    contactArc (p₁ R r a) (n₁ a) (n₂ a) (-R) ∪
    contactArc (p₂ R r a) (n₂ a) (n₃ a) r ∪
    contactArc (p₃ R r a) (n₃ a) (n₄ a) (-R)

structure NormalGraph (m : ℝ) (p u q v : Plane) (A : Set Plane)
    (E : Set (Plane × Plane)) : Prop where
  full : ChordEstimate m p u q v
  project : ∀ z ∈ A, ∃ n, (z,n) ∈ E
  split : ∀ {z n}, (z,n) ∈ E → z ∈ A ∧ ChordEstimate m p u z n ∧ ChordEstimate m z n q v
  pair : ∀ {z n w y}, (z,n) ∈ E → (w,y) ∈ E →
    ChordEstimate m z n w y ∨ ChordEstimate m w y z n

variable {m a s R t : ℝ} {p u q v r w : Plane} {A B : Set Plane}
  {E F : Set (Plane × Plane)} {G : CapGraph}

theorem NormalGraph.join (h : NormalGraph m p u q v A E) (k : NormalGraph m q v r w B F)
    (hm : 0 ≤ m) : NormalGraph m p u r w (A ∪ B) (E ∪ F) := by
  refine ⟨h.full.join k.full hm,?_,?_,?_⟩
  · rintro z (hz|hz)
    · obtain ⟨n,hn⟩ := h.project z hz
      exact ⟨n,.inl hn⟩
    obtain ⟨n,hn⟩ := k.project z hz
    exact ⟨n,.inr hn⟩
  · rintro z n (hz|hz)
    · obtain ⟨ha,hb,hc⟩ := h.split hz
      exact ⟨.inl ha,hb,hc.join k.full hm⟩
    obtain ⟨ha,hb,hc⟩ := k.split hz
    exact ⟨.inr ha,h.full.join hb hm,hc⟩
  rintro z n y l (hz|hz) (hy|hy)
  · exact h.pair hz hy
  · exact .inl ((h.split hz).2.2.join (k.split hy).2.1 hm)
  · exact .inr ((h.split hy).2.2.join (k.split hz).2.1 hm)
  exact k.pair hz hy

theorem NormalGraph.arc (h : ArcTrace G p u v s)
    (hu : NearTop a u) (hv : NearTop a v) (ha : 16*a ≤ 1/4)
    (hm : m ≤ |s|) :
    NormalGraph m p u (arcEnd p u v s) v (arcSection p u v s) (contactArc p u v s) := by
  refine ⟨(TraceEstimate.arc h hu hv ha hm).whole,?_,?_,?_⟩
  · intro z hz
    obtain ⟨n,hn,_,_,he⟩ := h.point hu hv ha hz
    refine ⟨n,hz,hn,?_⟩
    change z = arcEnd p u n s
    rw [he,arcEnd,smul_sub]
    abel
  · rintro z n ⟨hz,hn,he⟩
    change z = arcEnd p u n s at he
    obtain ⟨hx,hy⟩ := h.graph.bounds hz
    exact ⟨hz,ChordEstimate.arc (Up.of_near hu ha) hn hm hx
      (by rw [he,arcEnd,add_sub_cancel_left]),ChordEstimate.arc hn (Up.of_near hv ha) hm hy
      (by rw [he,arcEnd,arcEnd,smul_sub,smul_sub,smul_sub]; abel)⟩
  rintro z n y l ⟨_,hn,he⟩ ⟨_,hl,hf⟩
  change z = arcEnd p u n s at he
  change y = arcEnd p u l s at hf
  rcases le_total z.1 y.1 with hp|hp
  · exact .inl (ChordEstimate.arc hn hl hm hp
      (by rw [he,hf,arcEnd,arcEnd,smul_sub,smul_sub,smul_sub]; abel))
  exact .inr (ChordEstimate.arc hl hn hm hp
    (by rw [he,hf,arcEnd,arcEnd,smul_sub,smul_sub,smul_sub]; abel))

theorem Patch.normals (h : Patch G R t a) (hm : 0 ≤ m) (hR : m ≤ R) (ht : m ≤ t) :
    NormalGraph m (p₀ R t a) (n₀ a) (p₄ R t a) (n₄ a) (chain R t a) (contacts R t a) := by
  have hp : m ≤ |t| := ht.trans (le_abs_self t)
  have hq : m ≤ |-R| := by rw [abs_neg]; exact hR.trans (le_abs_self _)
  have h₁ := NormalGraph.arc h.first h.tiny.zero h.tiny.first h.tiny.small hp
  have h₂ := NormalGraph.arc h.second h.tiny.first h.tiny.second h.tiny.small hq
  have h₃ := NormalGraph.arc h.third h.tiny.second h.tiny.third h.tiny.small hp
  have h₄ := NormalGraph.arc h.fourth h.tiny.third h.tiny.last h.tiny.small hq
  exact ((h₁.join h₂ hm).join h₃ hm).join h₄ hm

end UniqueCFT.Geometry.FourArc
end
