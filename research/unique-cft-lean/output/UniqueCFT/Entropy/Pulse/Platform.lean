module

public import UniqueCFT.Entropy.Pulse.Transport
public import UniqueCFT.Entropy.WordConvex

/-!
# The two signs of a background change

The shrinking test loses at most the charge of two separated openings
on the same side of the null plane. For an enlarged test, convexity on
each finite matrix algebra first moves the loss to the opposite cut.
All comparisons are in the extended nonnegative reals.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge Set Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q C D A B U E X T : VonNeumannAlgebra H}

theorem chargeAt_le_of_interval (hΩ : ‖Ω‖ = 1) (h : C ≤ P) (k : Q ≤ D)
    (hp : Apart P X) (hd : Apart D X) : chargeAt Ω P Q X ≤ chargeAt Ω C D X := by
  apply chargeAt_le
  intro F hf hx
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (change_le hf hx Ω C D)
  exact sub_le_sub (hf.mutual_mono hΩ k (hd.symm.mono hx le_rfl))
    (hf.mutual_mono hΩ h (hp.symm.mono hx le_rfl))

/-- On removing two openings, the two remaining pieces generate the
commutant of the opposite wedge and both openings. -/
structure RemovedPair (Ω : H) (P Q A B U E X : VonNeumannAlgebra H) where
  left : VonNeumannAlgebra H
  right : VonNeumannAlgebra H
  left_le : left ≤ P
  right_le : right ≤ A
  rejoin : join right X = B
  core : join left right = cap (join U E) X
  opposite : Apart (join Q B) U
  separate : Apart right X
  openings : Apart (join U E) X
  approx : Approximable right
  test : (spatialGain Ω).test X

theorem RemovedPair.bound (d : RemovedPair Ω P Q A B U E X) (v : Vacuum Ω)
    (hpq : P ≤ Q) (hb : Apart Q B) :
    chargeAt Ω P Q B ≤ chargeAt Ω P Q A + chargeAt Ω U (join U E) X := by
  have hr := (le_join_left d.right X).trans_eq d.rejoin
  have hx := (le_join_right d.right X).trans_eq d.rejoin
  have ha : Apart (join Q d.right) X := (hb.mono le_rfl hx).join_left d.separate
  have hu : join Q d.right ≤ cap U X :=
    (d.opposite.mono (join_mono le_rfl hr) le_rfl).join_right ha
  have h₁ : cap (join U E) X ≤ join P d.right :=
    d.core.symm.le.trans (join_mono d.left_le le_rfl)
  have h₂ := chargeAt_le_of_interval v.unit h₁ hu
    (ha.mono (join_mono hpq le_rfl) le_rfl) (cap_apart U X)
  have h₃ : chargeAt Ω (cap (join U E) X) (cap U X) X ≤ chargeAt Ω U (join U E) X :=
    v.dual (le_join_left _ _) d.openings d.test
  rw [← d.rejoin, v.recovery.split v.unit v.finite (adjoins Ω) hpq
    (hb.mono le_rfl hr) (hb.mono le_rfl hx) d.separate d.approx (spatial_approximable d.test)]
  exact add_le_add (chargeAt_mono _ _ _ d.right_le) (h₂.trans h₃)

/-- On adding two openings, the second opening covers the enlargement
of the test. The first one covers the reflected cut. -/
structure AddedPair (Ω : H) (P Q A B E X T : VonNeumannAlgebra H) : Prop where
  cover : A ≤ join B X
  reflected : T ≤ join (join Q B) E
  separate : Apart B X
  openings : Apart (join (join Q B) E) X
  approx : Approximable B
  test : Approximable X
  compare : chargeAt Ω (join P B) (join Q B) X ≤ chargeAt Ω (join Q B) T X

theorem AddedPair.bound (d : AddedPair Ω P Q A B E X T) (v : Vacuum Ω)
    (hpq : P ≤ Q) (hb : Apart Q B) :
    chargeAt Ω P Q A ≤ chargeAt Ω P Q B + chargeAt Ω (join Q B) (join (join Q B) E) X := by
  have ha := d.openings.mono (le_join_left _ _) le_rfl
  have hx := ha.mono (le_join_left _ _) le_rfl
  refine (chargeAt_mono Ω P Q d.cover).trans ?_
  rw [v.recovery.split v.unit v.finite (adjoins Ω) hpq hb hx d.separate d.approx d.test]
  exact add_le_add le_rfl (d.compare.trans
    (chargeAt_le_of_interval v.unit le_rfl d.reflected ha d.openings))

theorem AddedPair.of_convex {M : ℝ → VonNeumannAlgebra H}
    (h₁ : M 1 = join P B) (h₀ : M 0 = join Q B)
    (ha : A ≤ join B X) (hr : M (-1) ≤ join (join Q B) E)
    (hx : Apart B X) (he : Apart (join (join Q B) E) X)
    (hb : Approximable B) (ht : Approximable X)
    (hc : ∀ F, Factor F → F ≤ X →
      ConvexOn ℝ (Icc (-1) 1) (fun t : ℝ => mutualInfo Ω F (M t))) :
    AddedPair Ω P Q A B E X (M (-1)) := by
  refine ⟨ha,hr,hx,he,hb,ht,?_⟩
  rw [← h₁, ← h₀]
  exact chargeAt_le_of_convex hc

end UniqueCFT.Entropy.PulseWord.Algebra
end
