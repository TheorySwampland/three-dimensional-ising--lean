module

public import UniqueCFT.Conformal.Spectrum.Move
public import UniqueCFT.Conformal.Spectrum.RotationAction
public import UniqueCFT.Conformal.Spectrum.Compact

/-! A spatial rotation and a translation put any two spacelike
points into opposite vertical wedges. Hence ordinary wedge duality
already suffices for locality of the completion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Completion

open Geometry.Wedge Geometry.Pulse QFTInfra.WightmanAxiom Set SpatialRotation

theorem positive_region {p : Point} (h : 0 < p.1) (k : 0 < p.2.2) : p ∈ region 0 := by
  apply mem_region_of_height (L := 0) (by exact continuous_const)
    (by intro x y; simp) h
  simpa using k

theorem negative_region {p : Point} (h : p.1 < 0) (k : p.2.2 < 0) : p ∈ opposite 0 := by
  rw [opposite,neg_zero,mem_preimage]
  exact positive_region (neg_pos.mpr h) (neg_pos.mpr k)

theorem vertical {p q : Point} (hs : spacelike p q) :
    ∃ (a : Circle) (b : Point), turn a p + b ∈ region 0 ∧ turn a q + b ∈ opposite 0 := by
  rw [spacelike_dist] at hs
  obtain ⟨a,ha⟩ := align (position p) (position q)
    (dist_pos.mp ((abs_nonneg _).trans_lt hs))
  let x := turn a p
  let y := turn a q
  have hq : y.1 < x.1 := by
    dsimp only [x,y]
    rw [coordinates,coordinates]
    simp only [ofSpaceTime]
    linarith [(abs_lt.mp hs).2]
  have hv : y.2.2 < x.2.2 := by
    dsimp only [x,y]
    rw [coordinates,coordinates]
    simp only [ofSpaceTime]
    linarith [(abs_lt.mp hs).1]
  let b : Point := (-(x.1+y.1)/2,0,-(x.2.2+y.2.2)/2)
  refine ⟨a,b,positive_region ?_ ?_,negative_region ?_ ?_⟩ <;>
    simp only [b,x,y,Prod.fst_add,Prod.snd_add] at * <;> linarith

variable (R : WightmanFamily 2) {N : Net (space R)}

theorem separates (hc : (Diamond.wedgeTranslation R).Covariant N.alg)
    (ha : ∀ (a : Circle) (S : Set Point), conjugate (unitary R a) (N.alg S) =
      N.alg (turn a '' S))
    (hd : (N.cut 0).commutant = N.alg (opposite 0)) : Separates N := by
  intro p q hs
  obtain ⟨a,b,hp,hq⟩ := vertical hs
  let e := (turn a).trans (Homeomorph.addRight b)
  let u := translationUnitary R (Diamond.nullFrame.symm b) * unitary R a
  have he (S : Set Point) : conjugate u (N.alg (e ⁻¹' S)) = N.alg S := by
    rw [show u = _ * _ from rfl, conjugate_mul,ha,translate R hc, image_image]
    exact congrArg N.alg (image_preimage_eq S e.surjective)
  refine ⟨e ⁻¹' region 0,e ⁻¹' opposite 0,(isOpen_region _).preimage e.continuous,
    (isOpen_opposite _).preimage e.continuous,hp,hq,?_,?_⟩
  · intro x hx y hy
    rw [spacelike_turn a,spacelike_translate b]
    exact spacelike_opposite hx hy
  · have hi : Function.Injective (conjugate u) := Function.LeftInverse.injective
      (show Function.LeftInverse (conjugate u⁻¹) (conjugate u) from conjugate_inv u)
    apply hi
    rw [← conjugate_commutant,he,he,← hd,VonNeumannAlgebra.commutant_commutant]
    rfl

end UniqueCFT.GNS.Spectrum.Completion
end
