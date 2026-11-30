module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField
public import NonzeroQFT.OSTensor

/-! Finite external products of real Schwartz tests. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom
open scoped BigOperators

/-- The pointwise external product of finitely many real one-point Schwartz tests
is itself a real Schwartz test on the configuration space. -/
theorem exists_realSchwartzTensor (n : ℕ) (f : Fin n → RealTest) :
    ∃ t : SchwartzMap (Config 2 n) ℝ, ∀ x, t x = ∏ i, f i (x i) := by
  induction n with
  | zero =>
      let t : SchwartzMap (Config 2 0) ℝ :=
        { toFun := fun _ => 1
          smooth' := contDiff_const
          decay' := fun k j =>
            ⟨‖(0 : Config 2 0)‖ ^ k * ‖iteratedFDeriv ℝ j (fun _ : Config 2 0 => (1 : ℝ)) 0‖,
              fun x => by rw [Subsingleton.elim x (0 : Config 2 0)]⟩ }
      refine ⟨t, fun x => ?_⟩
      change (1 : ℝ) = ∏ i, f i (x i)
      simp
  | succ n ih =>
      obtain ⟨t, ht⟩ := ih (fun i => f i.castSucc)
      let e : Config 2 1 ≃L[ℝ] Point 2 := ContinuousLinearEquiv.funUnique (Fin 1) ℝ (Point 2)
      let lastTest := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e (f (Fin.last n))
      let split := NonzeroQFT.configSplit 2 n 1
      refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ split (t.externalProduct lastTest),
        fun x => ?_⟩
      rw [Fin.prod_univ_castSucc]
      change (t.externalProduct lastTest) (split x) = _
      rw [SchwartzMap.externalProduct_apply, ht]
      rfl

/-- The external product of real tests, viewed as a complex Schwartz test. -/
theorem exists_realTensor (n : ℕ) (f : Fin n → RealTest) :
    ∃ t : Test 2 n, ∀ x, t x = (∏ i, f i (x i) : ℝ) := by
  obtain ⟨t, ht⟩ := exists_realSchwartzTensor n f
  exact ⟨t.postcompCLM Complex.ofRealCLM, fun x => congrArg Complex.ofReal (ht x)⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
