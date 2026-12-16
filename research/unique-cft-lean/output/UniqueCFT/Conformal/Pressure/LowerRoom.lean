module

public import UniqueCFT.Conformal.Pressure.UpperRoom
public import UniqueCFT.Conformal.Pressure.VerticalRoom
public import UniqueCFT.Conformal.Pressure.Budget.Swap

/-! The lower test is the upper test of the exchanged rails after
one vertical displacement. The displacement preserves the local
density, so that the two rails require only one estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {a L : ℝ}

theorem lowerTest_alg (D : CutData K.system) (a : ℝ) {U : Set Point} (ho : IsOpen U) :
    lowerTest D a (G.net.alg U) =
      conjugate (K.weyl.vertical (-a)) (G.net.alg (switchRails a '' U)) := by
  have hi : IsOpen ((fun p : Point => p + (-a,0,0)) '' U) :=
    (Homeomorph.addRight (-a,0,0)).isOpenMap _ ho
  rw [lowerTest,railShift,UniqueCFT.Modular.Table.translate_eq (N := G.net) D.covariant,
    K.mirror_image _ hi,K.vertical_image _ _ (switch_open _ ho),image_image]
  apply congrArg G.net.alg
  have he (p : Point) : nullMove 0 0 (-a) (switchRails a p) = reflect (p + (-a,0,0)) := by
    simp [nullMove,switchRails,reflect,sub_eq_add_neg,add_left_comm,add_comm]
  ext p
  constructor
  · rintro ⟨q,hq,heq⟩
    exact ⟨q,hq,(he q).trans ((congrArg reflect heq).trans (reflect_twice p))⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q,hq,((congrArg reflect (he q)).trans (reflect_twice _)).symm⟩

theorem lowerTest_join (D : CutData K.system) (j : Rails a L) :
    lowerTest D a (join (G.net.alg j.upper) (G.net.alg (tails a L))) =
    conjugate (K.weyl.vertical (-a))
      (join (G.net.alg j.swap.lower) (G.net.alg (tails a L))) := by
  have he : switchRails a '' j.upper = j.swap.lower := by
    simpa only [Rails.swap_swap] using j.swap.switch_upper
  rw [show lowerTest D a (join (G.net.alg j.upper) (G.net.alg (tails a L))) =
      join (lowerTest D a (G.net.alg j.upper)) (lowerTest D a (G.net.alg (tails a L))) by
        rw [lowerTest,conjugate_join,Conjugation.image_join]; rfl,
    lowerTest_alg D _ j.open_upper, lowerTest_alg D _ (open_tails _ _),
    he,Budget.switch_tail_image,conjugate_join]

theorem lower_room (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1) (hu : UpperRoom G a)
    {i j : Rails.GuardedPair a L} (_e : i ≤ j) (x : ℝ) (hx : x ∈ Ioo 0 L) :
    LocalRoom G (lowerTest D a (join (G.net.alg j.val.upper) (G.net.alg (tails a L))))
      (-j.val.k) x := by
  let t : Rails.GuardedPair a L := ⟨j.val.swap,j.property.swap⟩
  have hd := (hu (i := t) (j := t) le_rfl x hx).vertical K hΩ (-a)
  have he : const (-a) + t.val.g = -j.val.k := by
    funext y
    change -a + (a - j.val.k y) = -j.val.k y
    rw [sub_eq_add_neg,neg_add_cancel_left]
  rw [he] at hd
  rw [lowerTest_join D]
  exact hd

end UniqueCFT.Entropy.Pressure
end
