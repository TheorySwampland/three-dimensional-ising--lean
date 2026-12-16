module

public import UniqueCFT.Geometry.ArcInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At every point of the patch a sufficiently small disk on either
side is disjoint from the wall. The same estimate covers the circular
ends by extending the ordered chord to the retained part of the disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.FourArc

open Set Real Metric

variable {G : CapGraph} {R r a s : ℝ} {p u q v : Plane}

private theorem away_signed (hu : Up u) (hh : 2*|s| * |dot u (q-p)| ≤ (q.1-p.1)^2) :
    |s| ≤ dist (asComplex q) (asComplex (p-s • u)) := by
  apply away (abs_nonneg _)
  have he : square (q - (p - s • u)) = square (q-p) + s^2*square u + 2*s*dot u (q-p) := by
    simp only [square,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub]
    ring
  have hx : (q.1-p.1)^2 ≤ square (q-p) := by
    simp only [square,dot,Prod.fst_sub,Prod.snd_sub]
    linarith only [sq_nonneg (q.2-p.2)]
  have hh' := neg_le_abs (s*dot u (q-p))
  rw [abs_mul] at hh'
  rw [he,hu.unit,sq_abs]
  linarith only [hx,hh,hh']

theorem ChordEstimate.clear (h : ChordEstimate (2*|s|) p u q v ∨ ChordEstimate (2*|s|) q v p u) :
    |s| ≤ dist (asComplex q) (asComplex (p-s • u)) := by
  rcases h with h|h
  · exact away_signed h.start h.first
  apply away_signed h.finish
  have hh : dot u (q-p) = -dot u (p-q) := by simp only [dot,Prod.fst_sub,Prod.snd_sub]; ring
  rw [hh,abs_neg,sub_sq_comm]
  exact h.last

private theorem near_base (h : Patch G R r a) (hq : ‖asComplex q‖ = G.T)
    (hx : |q.1| ≤ G.T/2) (hy : 0 < q.2)
    (he : q.1 ≤ 0 ∨ G.b ≤ q.1 ∨ q.2 ≤ 0) :
    ∃ n, Up n ∧ q = G.T • n ∧ (q.1 ≤ (p₀ R r a).1 ∨ (p₄ R r a).1 ≤ q.1) := by
  have hs : square q = G.T^2 := by
    rw [← hq,Complex.sq_norm]
    rfl
  have hh : q.1 ≤ 0 ∨ G.b ≤ q.1 := he.imp_right (fun ht => ht.resolve_right hy.not_ge)
  have ht := diskSide.steep (show q ∈ diskSide G.T G.b from ⟨hx,hh,hy,hs⟩)
  let n := G.T⁻¹ • q
  have hi := inv_pos.mpr G.pos
  refine ⟨n,⟨?_,?_,mul_pos hi hy⟩,(smul_inv_smul₀ G.pos.ne' q).symm,?_⟩
  · rw [show n = _ from rfl,square_smul,hs,← mul_pow,inv_mul_cancel₀ G.pos.ne',one_pow]
  · change |G.T⁻¹*q.1| ≤ G.T⁻¹*q.2
    rw [abs_mul,abs_of_pos hi]
    exact mul_le_mul_of_nonneg_left ht hi.le
  simpa only [p₀,n₀,normal_zero,Prod.smul_fst,smul_eq_mul,mul_zero,← h.endx] using hh

theorem Patch.clear_contact (h : Patch G R r a) (hp : (p,u) ∈ contacts R r a)
    (hR : 2*|s| ≤ R) (hr : 2*|s| ≤ r) (ht : 2*|s| ≤ G.T/4) :
    ∀ z ∈ G.wall, |s| ≤ dist z (asComplex (p-s • u)) := by
  have hm := mul_nonneg two_pos.le (abs_nonneg s)
  have hw := h.normals hm hR hr
  obtain ⟨hz,hs,hf⟩ := hw.split hp
  obtain ⟨hx,hy⟩ := h.contact hz
  have hu : |p.1| ≤ G.T/4 := (abs_of_nonneg hx.1).trans_le (hx.2.trans G.short)
  have hv : G.T/2 ≤ p.2 :=
    (G.height_range (hu.trans (by linarith only [G.pos]))).1.trans_eq hy
  rintro z (⟨x,he,rfl⟩|⟨he,hi⟩)
  · have hh : x ∈ Prod.fst '' chain R r a := by
      rw [(h.tiny.graph h.outer h.inner).1.extent,← h.endx]
      exact he
    obtain ⟨w,hq,rfl⟩ := hh
    obtain ⟨n,hn⟩ := hw.project w hq
    rw [show G.edge w.1 = asComplex w by exact Complex.ext rfl (h.trace w hq)]
    exact ChordEstimate.clear (hw.pair hp hn)
  rcases le_or_gt (G.T/4) (dist z (asComplex p)) with hd|hd
  · have hk : dist (asComplex (p-s • u)) (asComplex p) = |s| := by
      rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _),dist_sq,sub_right_comm,sub_self,
        zero_sub,square_neg,square_smul,hs.finish.unit,mul_one,sq_abs]
    linarith only [dist_triangle z (asComplex (p-s • u)) (asComplex p),hd,hk,ht]
  rw [dist_eq_norm] at hd
  have h₁ := (Complex.abs_re_le_norm _).trans_lt hd
  have h₂ := (Complex.abs_im_le_norm _).trans_lt hd
  simp only [Complex.sub_re,Complex.sub_im,asComplex] at h₁ h₂
  obtain ⟨n,hn,hn',hl⟩ := near_base (q := (z.re,z.im)) h he
    (by
      change |z.re| ≤ _
      rw [abs_le]
      constructor <;> linarith only [(abs_lt.mp h₁).1,(abs_lt.mp h₁).2,
        (abs_le.mp hu).1,(abs_le.mp hu).2])
    (by change 0 < z.im; linarith only [(abs_lt.mp h₂).1,hv,G.pos]) hi
  have hT : 2*|s| ≤ |G.T| := ht.trans (by rw [abs_of_pos G.pos]; linarith only [G.pos])
  apply ChordEstimate.clear (q := (z.re,z.im)) (v := n)
  rcases hl with hl|hl
  · right
    refine (ChordEstimate.arc hn h.tiny.up₀ hT hl ?_).join hs hm
    rw [hn',p₀,← h.radius,smul_sub]
  left
  refine hf.join (ChordEstimate.arc h.tiny.up₄ hn hT hl ?_) hm
  rw [hn',closure,← h.radius,smul_sub]

theorem Patch.support_contact (h : Patch G R r a) (hp : (p,u) ∈ contacts R r a)
    (hs : s ≠ 0) (hR : 2*|s| ≤ R) (hr : 2*|s| ≤ r) (ht : 2*|s| ≤ G.T/4) :
    Supports G.body p u s := by
  have hc := h.clear_contact hp hR hr ht
  obtain ⟨hz,hx,_⟩ := (h.normals (mul_nonneg two_pos.le (abs_nonneg s)) hR hr).split hp
  obtain ⟨hy,hz'⟩ := h.contact hz
  rw [Supports]
  rcases hs.lt_or_gt with hs|hs
  · rw [ite_eq_right hs.not_gt,abs_of_neg hs]
    rw [abs_of_neg hs] at hc
    exact CapGraph.negative_disk (neg_pos.mpr hs) hx.finish (by rw [neg_neg]) hy hz' hc
  rw [ite_eq_left hs,abs_of_pos hs]
  rw [abs_of_pos hs] at hc
  exact CapGraph.positive_disk hs hx.finish rfl hy hz' hc

end UniqueCFT.Geometry.FourArc
end
