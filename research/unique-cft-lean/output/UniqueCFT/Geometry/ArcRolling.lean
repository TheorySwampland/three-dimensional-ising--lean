module

public import UniqueCFT.Geometry.ArcTouch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both endpoint normals control the whole four-arc graph. No
assumption on which supporting circles are larger is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.FourArc

open Set Real

structure TraceEstimate (m : ℝ) (p u q v : Plane) (E : Set Plane) : Prop where
  whole : ChordEstimate m p u q v
  split : ∀ z ∈ E, ∃ w, ChordEstimate m p u z w ∧ ChordEstimate m z w q v

variable {m a s : ℝ} {p q r u v w : Plane} {E F : Set Plane} {G : CapGraph}

theorem TraceEstimate.join (h : TraceEstimate m p u q v E)
    (k : TraceEstimate m q v r w F) (hm : 0 ≤ m) : TraceEstimate m p u r w (E ∪ F) := by
  refine ⟨h.whole.join k.whole hm,?_⟩
  rintro z (hz|hz)
  · obtain ⟨n,ha,hb⟩ := h.split z hz
    exact ⟨n,ha,hb.join k.whole hm⟩
  obtain ⟨n,ha,hb⟩ := k.split z hz
  exact ⟨n,h.whole.join ha hm,hb⟩

theorem TraceEstimate.arc (h : ArcTrace G p u v s)
    (hu : NearTop a u) (hv : NearTop a v) (ha : 16*a ≤ 1/4)
    (hm : m ≤ |s|) : TraceEstimate m p u (arcEnd p u v s) v (arcSection p u v s) := by
  have hp := Up.of_near hu ha
  have hq := Up.of_near hv ha
  refine ⟨ChordEstimate.arc hp hq hm (h.graph.bounds h.graph.start).2
    (by rw [arcEnd,add_sub_cancel_left]),?_⟩
  intro z hz
  obtain ⟨n,hn,_,_,he⟩ := h.point hu hv ha hz
  obtain ⟨hx,hy⟩ := h.graph.bounds hz
  exact ⟨n,ChordEstimate.arc hp hn hm hx (by rw [he,smul_sub]; abel),
    ChordEstimate.arc hn hq hm hy (by rw [he,arcEnd,smul_sub,smul_sub]; abel)⟩

variable {R t : ℝ}

theorem Patch.estimate (h : Patch G R t a) (hm : 0 ≤ m) (hR : m ≤ R) (ht : m ≤ t) :
    TraceEstimate m (p₀ R t a) (n₀ a) (p₄ R t a) (n₄ a) (chain R t a) := by
  have hp : m ≤ |t| := ht.trans (le_abs_self t)
  have hq : m ≤ |-R| := by rw [abs_neg]; exact hR.trans (le_abs_self _)
  have h₁ := TraceEstimate.arc h.first h.tiny.zero h.tiny.first h.tiny.small hp
  have h₂ := TraceEstimate.arc h.second h.tiny.first h.tiny.second h.tiny.small hq
  have h₃ := TraceEstimate.arc h.third h.tiny.second h.tiny.third h.tiny.small hp
  have h₄ := TraceEstimate.arc h.fourth h.tiny.third h.tiny.last h.tiny.small hq
  exact ((h₁.join h₂ hm).join h₃ hm).join h₄ hm

theorem ChordEstimate.from_start (h : ChordEstimate (2*m) p u q v) (hm : 0 ≤ m) :
    m^2 ≤ square (q - (p + m • u)) := by
  have he : square (q - (p + m • u)) = square (q-p) + m^2*square u - 2*m*dot u (q-p) := by
    simp only [square,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_add,Prod.snd_add]
    ring
  have hx : (q.1-p.1)^2 ≤ square (q-p) := by
    simp only [square,dot,Prod.fst_sub,Prod.snd_sub]
    linarith only [sq_nonneg (q.2-p.2)]
  rw [he,h.start.unit]
  linarith only [h.first,hx,mul_le_mul_of_nonneg_left (le_abs_self (dot u (q-p)))
    (mul_nonneg two_pos.le hm)]

theorem ChordEstimate.to_end (h : ChordEstimate (2*m) p u q v) (hm : 0 ≤ m) :
    m^2 ≤ square (p - (q - m • v)) := by
  have he : square (p - (q - m • v)) = square (q-p) + m^2*square v - 2*m*dot v (q-p) := by
    simp only [square,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub]
    ring
  have hx : (q.1-p.1)^2 ≤ square (q-p) := by
    simp only [square,dot,Prod.fst_sub,Prod.snd_sub]
    linarith only [sq_nonneg (q.2-p.2)]
  rw [he,h.finish.unit]
  linarith only [h.last,hx,mul_le_mul_of_nonneg_left (le_abs_self (dot v (q-p)))
    (mul_nonneg two_pos.le hm)]

end UniqueCFT.Geometry.FourArc
end
