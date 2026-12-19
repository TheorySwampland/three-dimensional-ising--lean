module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Kernel
public import StressTensor.IsingIII.OPE.Buffered.Tube.Word
public import StressTensor.IsingIII.OPE.Buffered.Tube.Spectrum

/-! Specialization to a single vacuum insertion. The momentum test
lives on the original spacetime rather than a singleton product. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {Label : Type*} {J : JointField 2 H Label} {W : JointDistribution 2 Label}

private theorem one_test (f : SchwartzMap (Point 2) ℂ) (x : Config 2 1) :
    test 1 f x = ∏ i : Fin 1, physicsFourierFlatInvCLM f (x i) := by
  rw [Fin.prod_univ_one]
  change physicsFourierFlatInvCLM f (flattenCLEquivReal 1 (2+1) x) =
    physicsFourierFlatInvCLM f (x 0)
  apply congrArg (physicsFourierFlatInvCLM f)
  ext i
  fin_cases i <;> rfl

private theorem singleton_vector (J : JointField 2 H Label) (l : Label)
    (f : SchwartzMap (Point 2) ℂ) :
    J.wordVector (fun _ : Fin 1 => l) (fun _ => f) = (J.act l f J.vacuum).val := by
  simp only [JointField.wordVector, JointField.vector, JointField.word, List.ofFn_succ,
    List.ofFn_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem single_support (hJ : J.IsRegular) (hW : J.Represents W) (hs : JointSpectralSupport W)
    (l : Label) (T : SchwartzMap (Point 2) ℂ →L[ℂ] H) (hT : ∀ f, T f = (J.act l f J.vacuum).val)
    (u : H) :
    HasFourierSupportInDualCone (ForwardConeFlat 2 1)
      ((innerSL ℂ u).comp (T.comp physicsFourierFlatInvCLM)) := by
  intro f hf
  let k := fun _ : Fin 1 => l
  let g := physicsFourierFlatInvCLM f
  have hz : T g = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [hT, ← singleton_vector J l g,
      word_gram hJ hW k k (fun _ => g) (fun _ => g) (test 1 f) (test 1 f)
        (one_test f) (one_test f), ← productTest_apply_distribution]
    apply joint_spectrum hs
    intro p hp hp'
    apply hp
    rw [productTest_apply, show f (section43SplitRightFlat 2 1 1 p) = 0 by
      by_contra hne
      exact hf _ hne (split_spectrum (n := 1) (m := 1) hp').2, mul_zero]
  change ⟪u,T g⟫_ℂ = 0
  rw [hz, inner_zero_right]

#check @single_support
#print axioms single_support

end StressTensor.IsingIII.OPE.Buffered.Tube
end
