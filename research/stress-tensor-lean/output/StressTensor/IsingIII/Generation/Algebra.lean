module

public import StressTensor.IsingIII.Generation.Basic
public import StressTensor.IsingIII.DoubleCone.Graph.Preservation
public import StressTensor.IsingIII.DoubleCone.MatrixTest.Basic
public import UniqueCFT.Entropy.Planar.CompressionPair

/-! The tensor algebra is determined by the closed graphs of all
compactly supported real nine-component smearings. The graphs are
taken on the original Hilbert space, before restricting to any sector. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointField)
open scoped Topology InnerProductSpace SchwartzMap
open QFTModel.Ising3D (RealTest)
open UniqueCFT.Entropy.Planar
open UniqueCFT.Entropy.PulseWord.Algebra
open StressTensor.IsingIII.DoubleCone (TensorTest)
open StressTensor.IsingIII.RealTime.Schur (SymmetricGraph)
open scoped LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type*} (J : JointField 2 H Λ) (S : JointField.TensorLabel 2 Λ)

abbrev Window := Fin 3 × Fin 3 → RealTest

def tensorOp (f : Window) : H →ₗ.[ℂ] H :=
  J.smearTensor S (fun k => JointField.complexify (f k))

theorem tensorOp_apply (f : Window) (x : J.domain) :
    tensorOp J S f x =
      ∑ k : Fin 3 × Fin 3, (J.act (S k.1 k.2) (JointField.complexify (f k)) x).val := by
  change (∑ k : Fin 3 × Fin 3, J.domain.subtype.comp
    (J.act (S k.1 k.2) (JointField.complexify (f k)))) x = _
  rw [LinearMap.sum_apply]
  rfl

variable [CompleteSpace H]

/-- Self-adjoint tests for the commutant of the generated algebra. -/
def guards (O : Set (Point 2)) : Operators H :=
  {B | IsSelfAdjoint B ∧ ∀ f : TensorTest O,
    DoubleCone.Graph.Preserves (tensorOp J S f.val).closure.graph B}

def algebra (O : Set (Point 2)) : VonNeumannAlgebra H := dual (guards J S O)

variable {O V : Set (Point 2)} {A B : H →L[ℂ] H}

theorem mem_algebra :
    B ∈ algebra J S O ↔ ∀ A ∈ guards J S O, A * B = B * A :=
  mem_dual_selfAdjoint (fun _ h => h.1)

theorem algebra_mono (h : O ⊆ V) : algebra J S O ≤ algebra J S V := by
  intro X hX
  rw [mem_algebra] at hX ⊢
  exact fun Y hY => hX Y ⟨hY.1, fun f => hY.2 ⟨f.val, fun k => (f.property k).mono h⟩⟩

theorem guard_mem (hA : A ∈ guards J S O) : A ∈ (algebra J S O).commutant :=
  VonNeumannAlgebra.mem_commutant_iff.mpr fun _ h => ((mem_algebra J S).mp h A hA).symm

/-- Every element of the commutant preserves the closed graphs. -/
theorem preserves_graph (hB : B ∈ (algebra J S O).commutant)
    (f : TensorTest O) (hc : (tensorOp J S f.val).IsClosable) :
    DoubleCone.Graph.Preserves (tensorOp J S f.val).closure.graph B := by
  let T := (tensorOp J S f.val).closure
  have ht : IsClosed (T.graph : Set (H × H)) := hc.closure_isClosed
  have hg : IsClosed (SymmetricGraph.graph T : Set (Double.Space H)) :=
    ht.preimage (WithLp.prodContinuousLinearEquiv 2 ℂ H H).continuous
  apply (DoubleCone.Graph.preserves_double T B).mpr
  exact preserve_relation (X := guards J S O) (fun _ h => h.1) hg
    (fun A hA => (DoubleCone.Graph.preserves_double T A).mp (hA.2 f)) hB

/-- Affiliation with a larger algebra implies inclusion of the generated
stress algebra. Only bounded self-adjoint commutant tests are needed. -/
theorem algebra_le {M : VonNeumannAlgebra H}
    (hM : ∀ f : TensorTest O, QFTInfra.WightmanAxiom.IsAffiliated (tensorOp J S f.val) M) :
    algebra J S O ≤ M := by
  intro X hX
  rw [← VonNeumannAlgebra.commutant_commutant M]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro B hB
  have hh (Y : H →L[ℂ] H) (hY : Y ∈ M.commutant) (hy : IsSelfAdjoint Y) :
      Y * X = X * Y :=
    (mem_algebra J S).mp hX Y ⟨hy, fun f => (hM f).2 Y hY⟩
  have hr := hh (B + star B) (add_mem hB (star_mem hB))
    (by rw [IsSelfAdjoint, star_add, star_star, add_comm])
  have hi := hh (Complex.I • (B - star B))
    (M.commutant.toStarSubalgebra.smul_mem (sub_mem hB (star_mem hB)) _)
    (by rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_I, star_sub, star_star,
      neg_smul, ← smul_neg, neg_sub])
  rw [smul_mul_assoc, mul_smul_comm] at hi
  have hd := smul_right_injective _ Complex.I_ne_zero hi
  rw [add_mul, mul_add] at hr
  rw [sub_mul, mul_sub] at hd
  have he := congrArg₂ (· + ·) hr hd
  rw [add_add_sub_cancel, add_add_sub_cancel, ← two_smul ℂ, ← two_smul ℂ] at he
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) he

end StressTensor.IsingIII.Generation
end
