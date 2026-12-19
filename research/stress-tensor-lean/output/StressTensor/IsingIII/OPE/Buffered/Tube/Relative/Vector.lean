module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Distribution

/-! A displacement can be smeared in a vacuum word before moving that
word into the tube. Its norm is tested by joining the smoothed word to
the unsmoothed adjoint. The scalar spectral theorem then suffices. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube

/-- Smear one adjacent letter with respect to its displacement from slot i. -/
def relativeVector (V : Test 2 (m+1) →L[ℂ] H) (b : Bool) (i : Fin m)
    (g : SchwartzMap (Point 2) ℂ) : Test 2 m →L[ℂ] H :=
  V.comp (outerTest (slot b i) i g)

theorem relativeVector_apply (V : Test 2 (m+1) →L[ℂ] H) (b : Bool) (i : Fin m)
    (g : SchwartzMap (Point 2) ℂ) (f : Test 2 m) :
    relativeVector V b i g f = V (splitTest (slot b i) i f g) := rfl

private theorem shift_slot (n : ℕ) (b : Bool) (i : Fin m) :
    slot b (Fin.natAdd n i) = Fin.natAdd n (slot b i) := by
  cases b <;> rfl

private theorem keep_left (j : Fin (m+1)) (u : Fin n) :
    (Fin.natAdd n j).succAbove (u.castAdd m) = u.castAdd (m+1) := by
  unfold Fin.succAbove
  split
  · rfl
  · rename_i h
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd] at h
    omega

private theorem keep_right (n : ℕ) (j : Fin (m+1)) (u : Fin m) :
    (Fin.natAdd n j).succAbove (Fin.natAdd n u) = Fin.natAdd n (j.succAbove u) := by
  unfold Fin.succAbove
  split <;> split <;> first
  | rfl
  | simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_natAdd] at *
    omega

private theorem append_insert {Λ : Type*} (l : Fin n → Λ) (k : Fin m → Λ)
    (a : Λ) (j : Fin (m+1)) :
    Fin.append l (j.insertNth a k) =
      Fin.insertNth (n := n+m) (Fin.natAdd n j) a (Fin.append l k) := by
  funext u
  cases u using Fin.succAboveCases (n := n+m) (Fin.natAdd n j) with
  | x => rw [Fin.append_right, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  | p u =>
    rw [Fin.insertNth_apply_succAbove]
    cases u using Fin.addCases with
    | left u => rw [keep_left, Fin.append_left, Fin.append_left]
    | right u => rw [keep_right, Fin.append_right, Fin.append_right, Fin.insertNth_apply_succAbove]

theorem splitTest_right (j : Fin (m+1)) (i : Fin m)
    (F : Test 2 n) (G : Test 2 m) (g : SchwartzMap (Point 2) ℂ) :
    F.conjTensorProduct (splitTest j i G g) =
      splitTest (n := n+m) (Fin.natAdd n j) (Fin.natAdd n i) (F.conjTensorProduct G) g := by
  apply SchwartzMap.ext
  intro y
  rw [SchwartzMap.conjTensorProduct_apply, splitTest_apply, splitTest_apply,
    SchwartzMap.conjTensorProduct_apply]
  simp only [splitFirst, splitLast, Function.comp_apply, keep_left, keep_right, mul_assoc]
  rw [show splitLast n (m+1) y ∘ j.succAbove =
      splitLast n m (y ∘ (Fin.natAdd n j).succAbove) by
    funext u
    simp only [splitLast, Function.comp_apply, keep_right]]

theorem relative_vector_frequency (V : Test 2 (m+1) →L[ℂ] H) (b : Bool) (i : Fin m)
    (g : SchwartzMap (Point 2) ℂ) (f : SchwartzMap (Momentum m) ℂ) :
    relativeVector V b i g (test m f) = V (test (m+1) (liftTest b i g f)) := by
  apply ext_inner_left ℂ
  intro u
  exact relative_frequency ((innerSL ℂ u).comp V) b i g f

variable [CompleteSpace H] {Λ : Type*} {J : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    (hJ : J.IsRegular) (hW : J.Represents W)

theorem relative_vector_gram (l : Fin n → Λ) (k : Fin m → Λ) (a : Λ)
    (b : Bool) (i : Fin m) (g : SchwartzMap (Point 2) ℂ) (F : Test 2 n) (G : Test 2 m) :
    ⟪distribution hJ hW l F,
      relativeVector (distribution hJ hW ((slot b i).insertNth a k)) b i g G⟫_ℂ =
    relative (W (n+m+1) ((slot b (Fin.natAdd n i)).insertNth a (pairLabels J l k)))
      b (Fin.natAdd n i) g (F.conjTensorProduct G) := by
  rw [relativeVector_apply, distribution_gram, relative_apply, splitTest_right, shift_slot]
  unfold pairLabels
  rw [append_insert]
  rfl

theorem relative_vector_support (hs : JointSpectralSupport W) (k : Fin m → Λ) (a : Λ)
    (b : Bool) (i : Fin m) (g : SchwartzMap (Point 2) ℂ) (u : H) :
    HasFourierSupportInDualCone (ForwardConeFlat 2 m) ((innerSL ℂ u).comp
      ((relativeVector (distribution hJ hW ((slot b i).insertNth a k)) b i g).comp (test m))) := by
  intro f hf
  let l : Fin (m+1) → Λ := (slot b i).insertNth a k
  let V := distribution hJ hW l
  have hz : relativeVector V b i g (test m f) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    conv_lhs => lhs; rw [relative_vector_frequency]
    rw [relative_vector_gram hJ hW l k a b i g, ← productTest_apply_distribution]
    apply relative_spectrum (joint_spectrum hs _ _)
    intro p hp hr
    apply hp
    rw [productTest_apply, show f (section43SplitRightFlat 2 (m+1) m p) = 0 by
      by_contra hn
      exact hf _ hn (split_spectrum (n := m+1) (m := m) hr).2, mul_zero]
  change ⟪u,relativeVector V b i g (test m f)⟫_ℂ = 0
  rw [hz, inner_zero_right]

/-- Norm convergence on all compact joint tests, for any relative Schwartz window. -/
theorem relative_vector_limit (hs : JointSpectralSupport W) (k : Fin m → Λ) (a : Λ)
    (b : Bool) (i : Fin m) (g : SchwartzMap (Point 2) ℂ) (f : Test 2 m)
    (hf : HasCompactSupport (⇑f)) (η : Config 2 m) (hη : ForwardDirection η) :
    Tendsto (fun ε : ℝ => ∫ x : Config 2 m, f x •
      point (relativeVector (distribution hJ hW ((slot b i).insertNth a k)) b i g)
        (approach x η ε)) (𝓝[>] 0)
      (𝓝 (distribution hJ hW ((slot b i).insertNth a k) (splitTest (slot b i) i f g))) :=
  point_limit _ (relative_vector_support hJ hW hs k a b i g) f hf η hη

#check @relativeVector
#print axioms relativeVector
#check @relativeVector_apply
#print axioms relativeVector_apply
#check @splitTest_right
#print axioms splitTest_right
#check @relative_vector_frequency
#print axioms relative_vector_frequency
#check @relative_vector_gram
#print axioms relative_vector_gram
#check @relative_vector_support
#print axioms relative_vector_support
#check @relative_vector_limit
#print axioms relative_vector_limit

end StressTensor.IsingIII.OPE.Buffered.Tube
end
