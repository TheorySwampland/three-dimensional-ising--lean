module

public import UniqueCFT.Lattice.Loop.Splice.Extend
public import UniqueCFT.Lattice.Loop.Splice.TipLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each extended probe contains the entire original wing. The added
parts are beyond the transverse strip and fit the enlarged angular
estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow Anchor Curve Geometry.Collar.Chart

namespace Guard

variable {g : Bend} {r b L ρ : ℝ} {z : ℂ} {i : Bool} {F : ℝ → Set ℂ}
    (h : Guard g r b)

include h

theorem extend_cover (hk : Splice.remote g r b L i ⊆ F ρ) :
    (if i then tail g r b L else head g r b) ⊆ extend g r i F ρ := by
  intro v hv
  refine ⟨?_,?_⟩
  · rcases lt_or_ge |line r v| (g.d/64) with ht|ht
    · exact Or.inl (h.actual_tip L i hv ht)
    exact Or.inr (hk (subset_closure ⟨hv,ht⟩))
  have hh : 0 < height r v := by
    cases i
    · exact (show v ∈ head g r b from hv).1.1
    exact (show v ∈ tail g r b L from hv).1.1
  exact fun he => hh.not_ge ((mem_closed_iff h.reserve.pos).mp he)

theorem extend_data (hl : 4*r ≤ L) (ho : F ρ ⊆ room g r b L i)
    (hz : z ∈ extend g r i F ρ) :
    0 < orient i (line r z) ∧ ‖z‖ ≤ 2*L ∧
    (|line r z| ≤ g.d/128 → z ∈ head g r b ∪ tail g r b (2*L)) ∧
    (if i then z ∈ rear r (2*b) (2*curvature) else z ∈ front r (2*b) (2*curvature) 1) := by
  have hh : 0 < height r z := by
    rw [height_norm,sub_pos]
    exact (sq_lt_sq₀ h.reserve.pos.le (norm_nonneg _)).mpr (extend_out hz)
  have hg := gap_pos hh
  have hc := mul_pos curvature_pos hg
  rcases hz.1 with ht|ht
  · have ha := h.tip_actual (by linarith only [hl,h.reserve.pos] : 4*r ≤ 2*L) i ⟨ht,hz.2⟩
    have hn := h.tip_norm ht
    have hu := (h.tip_height (i := i) ⟨ht,hz.2⟩).2
    have hk : height r z ≤ 2*curvature*gap r z := by linarith only [hu,hc]
    cases i
    · change z ∈ head g r b at ha
      refine ⟨h.inlet ha,by linarith only [hl,hn,h.reserve.pos],fun _ => Or.inl ha,?_⟩
      exact front_of_height (mul_pos two_pos curvature_pos).le hh hk
        (by linarith only [ha.1.2.2,hg])
    change z ∈ tail g r b (2*L) at ha
    have hx : z.re < 0 := neg_pos.mp ht.1
    refine ⟨neg_pos.mpr (h.outlet ha),by linarith only [hl,hn,h.reserve.pos],
      fun _ => Or.inr ha,?_⟩
    exact ⟨hh,hk,by linarith only [hg,mul_neg_of_pos_of_neg (mul_pos h.size h.reserve.pos) hx]⟩
  obtain ⟨hs,hn,hk,hx⟩ := ho ht
  refine ⟨by linarith only [hs,g.radius],hn.le,?_,?_⟩
  · intro hv
    have hm := le_abs_self (orient i (line r z))
    rw [abs_orient] at hm
    linarith only [hs,hm,hv]
  cases i
  · exact front_of_height (mul_pos two_pos curvature_pos).le hh hk.le
      (show 2*gap r z < 2*b*(2*r*z.re) from hx).le
  exact ⟨hh,hk.le,(show 2*(2*b*(2*r*z.re)) < gap r z from hx).le⟩

end Guard
end UniqueCFT.Entropy.Sweep.Splice
end
