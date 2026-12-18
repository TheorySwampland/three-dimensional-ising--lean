module

public import StressTensor.Shear.Matrix.Collision
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Tactic.Linarith

/-! Two independently movable groups of insertions fit in two disjoint
reserved balls. This includes the case of deleting the entire first group. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ b t r : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hs : IsScaleCovariant μ Δ} {x y m : Space μ} {l : List (Point 2)}
    {z w q : Point 2} {F : Ambient μ} {S C : Finset (Point 2)}

theorem Context.restrict (h : Context hμ hs x y m l C b F)
    (ht : 0 < t) (hb : t ≤ b) : Context hμ hs x y m l C t F := by
  refine ⟨ht,h.bounded,fun c hc => localSpace_mono μ (fun _ h => hb.trans_lt h)
    (h.away c hc),?_⟩
  intro k r hk
  refine h.eval k ⟨hk.pos,?_,hk.apart⟩
  intro z hz
  obtain ⟨c,hc,he⟩ := hk.near z hz
  exact ⟨c,hc,he.trans hb⟩

theorem Placed.combine (hp : Placed {z} S b r) (hzw : b+b ≤ radius (z-w))
    (hq : r + radius (q-w) ≤ b) :
    q ∉ S ∧ Placed {z,w} (insert q S) b r := by
  have he (u : Point 2) (hu : u ∈ S) : r + radius (u-z) ≤ b := by
    simpa using hp.near u hu
  have hh (u : Point 2) (hu : u ∈ S) : r+r ≤ radius (u-q) := by
    have ha := radius_triangle z u w
    rw [radius_sub z u] at ha
    linarith only [ha,hzw,hq,he u hu,radius_triangle u q w]
  have hn : q ∉ S := by
    intro h
    have he' := hh q h
    rw [sub_self,show radius (0:Point 2) = 0 by simp [radius]] at he'
    exact (add_pos hp.pos hp.pos).not_ge he'
  refine ⟨hn,hp.pos,?_,?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with h | h
    · exact ⟨w,by simp,h ▸ hq⟩
    exact ⟨z,by simp,he u h⟩
  intro u hu v hv hne
  rcases Finset.mem_insert.mp hu with h | h <;> rcases Finset.mem_insert.mp hv with g | g
  · exact (hne (h.trans g.symm)).elim
  · rw [h,radius_sub]
    exact hh _ g
  · rw [g]
    exact hh _ h
  exact hp.apart u h v g hne

theorem reserve (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (hm : Mode hcf.1 Δ m)
    (l : List (Point 2)) (hz : z ≠ 0) (hz' : z ∉ l) (hw : w ≠ 0) (hw' : w ∉ l)
    (hzw : z ≠ w) :
    ∃ b F, Context hμ hcf.1 x y m l {z,w} b F ∧ b+b ≤ radius (z-w) := by
  have hd : Disjoint (insert 0 l.toFinset) ({z,w} : Finset (Point 2)) := by
    rw [Finset.disjoint_right]
    intro c hc
    simp at hc
    rcases hc with rfl | rfl
    · simp [hz,hz']
    simp [hw,hw']
  obtain ⟨b,F,h⟩ := context hμ hcf hx hy hm hd
  have hp := half_pos (UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr hzw))
  refine ⟨_,F,h.restrict (lt_min h.pos hp) (min_le_left _ _),?_⟩
  exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq (add_halves _)

end StressTensor.Shear.Element
end
