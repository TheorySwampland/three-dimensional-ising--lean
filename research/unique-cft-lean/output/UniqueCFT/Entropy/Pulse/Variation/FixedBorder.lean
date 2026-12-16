module

public import UniqueCFT.Entropy.Pulse.Variation.Family
public import UniqueCFT.Entropy.Pulse.Variation.Place
public import UniqueCFT.Entropy.Pulse.StationSlice
import Mathlib.Tactic.Linarith

/-! Strict separation at the active edge from all three stationary
parts of the border. The spacelike graph is chosen just once at
the largest exterior. Lowering the active height preserves this
separation, even if the Lipschitz constants of nearby shapes diverge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p q r : Path} {f : Shape}
    {u z : Point} {i : Bool} {x c : ℝ}

theorem Outward.separate (hf : Outward s p f) (hw : Path.Straight (l++p++r))
    (hu : u ∈ (middlePiece R h τ k p f).border)
    (hz : z ∈ (middlePiece R h τ k p f).border) (hne : u ≠ z) : spacelike u z := by
  let a := (hf.admissible hw).pair
  have ha : Placed s l p r f a.val := ⟨rfl,neg_neg _⟩
  obtain ⟨F,hF⟩ := s.station_slice l p r hw a.val a.property ha hf
  have hb := hF.ambient_border ha
  rw [← place_border] at hb
  rw [← transport_spacelike h τ k l]
  refine F.separate (hb (mem_image_of_mem _ hu)) (hb (mem_image_of_mem _ hz)) ?_
  intro he
  exact hne ((transport_inverse h τ k l u).symm.trans
    ((congrArg _ he).trans (transport_inverse h τ k l z)))

theorem index_separate (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j : Index s p q)
    (hu : u ∈ (middlePiece R h τ k p j.val).border)
    (hz : z ∈ (middlePiece R h τ k p j.val).border) (hne : u ≠ z) : spacelike u z := by
  rcases j.property with hj|hj
  · exact hj.separate hw hu hz hne
  rw [middle_endpoint _ _ _ _ he] at hu hz
  exact hj.separate (other_straight he hw) hu hz hne

def fixedBorder (A : RailPiece R) (i : Bool) : Set Point :=
  A.left '' Icc (-R) R ∪ A.right '' Icc (-R) R ∪ A.side (!i) '' A.span (!i)

def edgePoint (R : ℝ) (i : Bool) (x c : ℝ) : Point := (R - orient i c,x,orient i R)

variable {A : RailPiece R}

theorem fixedBorder_compact (ha : A.Regular) (i : Bool) : IsCompact (fixedBorder A i) := by
  refine ((isCompact_Icc.image ha.left_cont).union
    (isCompact_Icc.image ha.right_cont)).union (isCompact_Icc.image ?_)
  have hh := ha.edge_cont (!i)
  unfold RailPiece.side
  fun_prop

theorem fixedBorder_subset (i : Bool) (A : RailPiece R) : fixedBorder A i ⊆ A.border := by
  rintro z (hz|hz)
  · exact .inl hz
  · exact .inr (mem_iUnion.mpr ⟨_,hz⟩)

theorem fixedBorder_height (ha : A.Regular) (hR : 0 < R) (hz : z ∈ fixedBorder A i) :
    z.2.2 ∈ Icc (-R) R := by
  rcases hz with (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|⟨u,_,rfl⟩
  · rwa [ha.left_u]
  · rwa [ha.right_u]
  · cases i <;> simp [RailPiece.side,hR.le]

theorem fixedBorder_ne (ha : A.Regular) (hR : 0 < R)
    (hl : (A.left (orient i R)).2.1 < x) (hr : x < (A.right (orient i R)).2.1)
    (hz : z ∈ fixedBorder A i) : A.side i x ≠ z := by
  intro he
  have hv : z.2.2 = orient i R := by rw [← he]; rfl
  have hu : z.2.1 = x := by rw [← he]; rfl
  rcases hz with (⟨u,_,rfl⟩|⟨u,_,rfl⟩)|⟨u,_,rfl⟩
  · rw [ha.left_u] at hv
    rw [hv] at hu
    exact hl.ne hu
  · rw [ha.right_u] at hv
    rw [hv] at hu
    exact hr.ne hu.symm
  · cases i <;> simp only [RailPiece.side,Bool.not_false,Bool.not_true,orient_true,
      orient_false] at hv <;> linarith only [hv,hR]

theorem edgePoint_separate (hc : c ≤ f i x) (hz : z.2.2 ∈ Icc (-R) R)
    (hs : spacelike ((middlePiece R h τ k p f).side i x) z) :
    spacelike (edgePoint R i x c) z := by
  cases i
  · simp only [spacelike,edgePoint,RailPiece.side,middlePiece,orient_false] at hs ⊢
    linarith only [hs,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hz.1)]
  · simp only [spacelike,edgePoint,RailPiece.side,middlePiece,orient_true] at hs ⊢
    linarith only [hs,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hz.2)]

end UniqueCFT.Entropy.Pulse.Variation
end
