module

public import UniqueCFT.Entropy.Pulse.Variation.Channel
public import UniqueCFT.Entropy.Pulse.Tube
import Mathlib.Tactic.Linarith

/-! The boundaries of the three projected pieces are the two moved
rims. They can be removed in their own frames, one at a time, including
the case when an exterior arm is empty. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra Set Metric
open Sweep (CircleCover)

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p r : Path} {f : Shape}
    {i : Rails (2*R) (duration h (l++p++r))} {F : Slice}

def mark (R h τ k : ℝ) (l : Path) : Set Point :=
  transport h τ k l '' (plane '' sphere (0 : ℂ) R)

theorem mark_closed (R h τ k : ℝ) (l : Path) : IsClosed (mark R h τ k l) :=
  (((isCompact_sphere (0 : ℂ) R).image continuous_plane).image
    (pathFrame h τ k true l).continuous).isClosed

private theorem projection_injective {x z : Point} (hx : x ∈ F.graph) (hz : z ∈ F.graph)
    (he : x.2 = z.2) : x = z := by
  by_contra hn
  have hs := F.separate hx hz hn
  simp [spacelike,he] at hs

theorem StationGraph.divide (hF : StationGraph s l p r i F)
    (ha : Placed s l p r f i) (hf : Outward s p f)
    {z : Point} (hz : z ∈ F.graph) (hw : 0 < (wholePiece i).margin z.2)
    (hl : z ∉ mark R h τ k l) (hr : z ∉ mark R h τ k (l++p)) :
    z ∈ (ambient R h τ k l p f).body ∨ z ∈ (leftArmPiece h τ k l i).body ∨
      z ∈ (rightArmPiece h τ k (l++p) i).body := by
  obtain ⟨hu,h₀,h₃⟩ := (wholePiece_margin i).mp hw
  have hv := abs_le.mp hu.le
  rcases lt_trichotomy z.2.1 (duration h l + endBend h τ k l * z.2.2 - width R z.2.2)
    with h₁ | h₁ | h₁
  · exact .inr (.inl ((leftArmPiece_regular _ _ _ _ _).graph_mem hF.left_border hz
      ((leftArmPiece_margin _ _ _ _ _ _ _).mpr ⟨hu,h₀,h₁⟩)))
  · have he := projection_injective hz (hF.start _ hv)
      (Prod.ext (by simp only [transport,move,rim,orient_false]; linarith only [h₁]) rfl)
    exact (hl (he.symm ▸ mem_image_of_mem _ (rim_circle s.radius false hv))).elim
  rcases lt_trichotomy z.2.1 (duration h (l++p) + endBend h τ k (l++p) * z.2.2 +
    width R z.2.2) with h₂ | h₂ | h₂
  · exact .inl ((ambient_regular _ _ _ _ _ hf.lip).graph_mem (hF.ambient_border ha) hz
      (ambient_margin.mpr ⟨hu,h₁,h₂⟩))
  · have he := projection_injective hz (hF.finish _ hv)
      (Prod.ext (by simp only [transport,move,rim,orient_true]; linarith only [h₂]) rfl)
    exact (hr (he.symm ▸ mem_image_of_mem _ (rim_circle s.radius true hv))).elim
  · exact .inr (.inr ((rightArmPiece_regular _ _ _ _ _).graph_mem hF.right_border hz
      ((rightArmPiece_margin _ _ _ _ _ _ _).mpr ⟨hu,h₂,h₃⟩)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {T : VonNeumannAlgebra H}

private theorem remove_mark (hp : Propagates N) (hc : CircleCover (planeNet N) R)
    (u : Frames N Ω h τ k) (l : Path) {B : Set Point} (ho : IsOpen B)
    (he : ∀ q ∈ F.graph ∩ B, q ∉ mark R h τ k l → q ∈ N.localRegion T) :
    F.graph ∩ B ⊆ N.localRegion T := by
  let U := {x | ∀ q ∈ F.graph, ¬spacelike x q → q ∈ B}
  have hU : IsOpen U := F.open_causal ho
  have h : N.alg U ≤ T := propagate_moved_circle hp hc F (pathFrame h τ k true l)
    (u.op l) (u.image l) pathFrame_plane hU ho (fun _ hx => hx) he
  exact fun _ hx => ⟨U,hU,F.graph_mem_causal hx.1 hx.2,h⟩

theorem StationGraph.recover (hF : StationGraph s l p r i F)
    (ha : Placed s l p r f i) (hf : Outward s p f)
    (hp : Propagates N) (hc : CircleCover (planeNet N) R)
    (u : Frames N Ω h τ k) :
    N.alg (wholePiece i).body ≤ join (N.alg (ambient R h τ k l p f).body)
      (join (N.alg (leftArmPiece h τ k l i).body) (N.alg (rightArmPiece h τ k (l++p) i).body)) := by
  let B := {z : Point | 0 < (wholePiece i).margin z.2}
  have hb : IsOpen B :=
    isOpen_lt continuous_const ((wholePiece_regular i).continuous_margin.comp continuous_snd)
  refine propagate_moved_circle hp hc F (pathFrame h τ k true l) (u.op l) (u.image l)
    pathFrame_plane (wholePiece_regular i).open_body hb
    (fun _ hx _ hy hn => (wholePiece_regular i).causal hF.whole_border hx hy hn) ?_
  intro z hz hl
  refine remove_mark hp hc u (l++p) (hb.sdiff (mark_closed R h τ k l)) ?_
    (show z ∈ F.graph ∩ (B \ mark R h τ k l) from ⟨hz.1,hz.2,hl⟩)
  intro y hy hr
  rcases hF.divide ha hf hy.1 hy.2.1 hy.2.2 hr with hm|hs|ht
  · exact ⟨_,(ambient_regular _ _ _ _ _ hf.lip).open_body,hm,le_join_left _ _⟩
  · exact ⟨_,(leftArmPiece_regular _ _ _ _ _).open_body,hs,
      (le_join_left _ _).trans (le_join_right _ _)⟩
  · exact ⟨_,(rightArmPiece_regular _ _ _ _ _).open_body,ht,
      (le_join_right _ _).trans (le_join_right _ _)⟩

end UniqueCFT.Entropy.Pulse.Variation
end
