module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Insertion.Basic
public import StressTensor.IsingIII.OPE.Buffered.Tube.WardCut
import IsingI.Cluster

/-! The marked vector pairs with a spectral word across a cut. The
translation polynomial is evaluated in the right word. With vacuum on
the left, density of tensor tests gives the formula at every position. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Insertion

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open OPE.Buffered.Tube
open Current (Time Space)
open scoped Topology SchwartzMap InnerProductSpace

variable {n m : ℕ} {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    (hY : Y.IsRegular) (hw : Y.Represents W) (hs : JointSpectralSupport W)
    (τ : JointField.TensorLabel 2 Λ)

include hs in
theorem vector_inner (l : Fin n → Λ) (k : Fin m → Λ) (i : Fin m)
    (h : Time) (η : Space) (t : Fin 10)
    {z : Position n} {w : Position m} {c : Fin 3 → ℂ}
    (hz : z ∈ forwardTube 2 n) (hw' : w ∈ forwardTube 2 m)
    (hc : splice z w c ∈ forwardTube 2 (n+m)) :
    ⟪vectors hY hw n l z, vector hY hw τ k i h η t w⟫_ℂ =
      scalar W τ (pairLabels Y l k) (Fin.natAdd n i) h η t (splice z w c) (w i) := by
  have he (r : Fin 10) (j : Fin 3) (b : Bool) :
      ⟪vectors hY hw n l z, point (branch hY hw τ k i h η r j b) w⟫_ℂ =
        reading W τ (pairLabels Y l k) (Fin.natAdd n i) h η r j b (splice z w c) :=
    relative_point_inner hY hw hs l k (τ 0 j) b i (window h η r j) hz hw' hc
  simp only [vector, scalar, inner_smul_right, inner_sum, inner_sub_right, he]

/-- The vacuum functional of a joint vector distribution is the represented
scalar distribution, including on correlated Schwartz tests. -/
theorem vacuum_distribution (l : Fin n → Λ) (F : Test 2 n) :
    ⟪Y.vacuum.val, distribution hY hw l F⟫_ℂ = W n l F := by
  let L := (innerSL ℂ Y.vacuum.val).comp (distribution hY hw l) - W n l
  apply sub_eq_zero.mp
  change F ∈ L.ker
  refine L.isClosed_ker.closure_subset_iff.mpr ?_ (IsingI.schwartzTensorDensity n F)
  apply Submodule.span_le.mpr
  rintro G ⟨g, hg⟩
  change ⟪Y.vacuum.val, distribution hY hw l G⟫_ℂ - W n l G = 0
  rw [distribution_real hY hw l g G hg]
  apply sub_eq_zero.mpr
  symm
  refine hw n l (fun j => JointField.complexify (g j)) G ?_
  intro x
  rw [hg x, Complex.ofReal_prod]
  rfl

theorem vacuum_inner (l : Fin n → Λ) (i : Fin n) (h : Time) (η : Space)
    (k : Fin 10) (z : Position n) :
    ⟪Y.vacuum.val, vector hY hw τ l i h η k z⟫_ℂ =
      scalar W τ l i h η k z (z i) := by
  have he (r : Fin 10) (j : Fin 3) (b : Bool) :
      ⟪Y.vacuum.val, point (branch hY hw τ l i h η r j b) z⟫_ℂ =
        reading W τ l i h η r j b z := by
    unfold branch reading Separation.branch point
    rw [relativeVector_apply, relative_apply, vacuum_distribution]
  simp only [vector, scalar, inner_smul_right, inner_sum, inner_sub_right, he]

#check @vector_inner
#print axioms vector_inner
#check @vacuum_distribution
#print axioms vacuum_distribution
#check @vacuum_inner
#print axioms vacuum_inner

end StressTensor.IsingIII.WardCharge.Observable.Local.Insertion
end
