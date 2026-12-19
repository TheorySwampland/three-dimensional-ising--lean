module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Agreement
public import StressTensor.IsingIII.OPE.Buffered.Tube.Chain.Matrix
public import StressTensor.IsingIII.OPE.Buffered.Tube.Transfer
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Continuation

/-! Agreement with the physical fields on magnetic words determines the
central operators even when both exterior words contain other fields.
The operators need no bounds on the additional field components. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open UniqueCFT UniqueCFT.GNS.Spectrum QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsContinuation SeparatedKernel ExtendsStress stressLabel)
open UniqueCFT.Diamond.Domain.Magnetic.Plane (foot)
open QFTInfra.WickRotationReconstruction (wickRotate)

variable {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {mesh : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν ζ μ R Δ} {p₀ : NormalizationTest} {ha : IsVanishingMesh mesh}
    (D : RealTime.Source h p₀ ha) (M : RealTime.Unit.Model μ R p₀)
    {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {W : JointDistribution 2 Λ}
    {σ : Λ} {τ : JointField.TensorLabel 2 Λ} {K : SeparatedKernel Λ}
    {k : ℕ}

open Block (scalar)
open RealTime.Chain (Between)

theorem physical_value (l : Fin n → RealTime.Label) (X : Config 2 n)
    (ht : StrictMono fun i => X i 0) :
    orderedValue (D.wightman M n l) (wickRotate X) =
      RealTime.Kernel.value (fun u => RealTime.Kernel.byLabel D M (l u)) (wickRotate X) := by
  let A := Block.mk n l X
  have hm : A.Strict := ht
  rw [ordered_read (D.joint_spectral M) A hm, Block.read,
    RealTime.Kernel.label_point D M A.label hm.after.mem, ← wick_future]
  exact RealTime.Kernel.value_translate _ (RealTime.Kernel.wick_ordered _ ht) _

theorem block_between (l : Fin k → Λ) {x : Config 2 k} {b : Fin (k+1) → ℝ}
    (hb : Between x (Equiv.refl _) b) :
    (Block.mk k l x).Between (b 0) (b (Fin.last k)) := by
  refine ⟨⟨hb.ordered,fun i => ?_⟩,hb.ordered,fun i => ?_⟩
  · exact lt_of_le_of_lt (hb.increasing.monotone (Fin.zero_le i.castSucc)) (hb i).1
  · exact (hb i).2.trans_le (hb.increasing.monotone (Fin.le_last i.succ))

/-- The central component lists give equal vacuum distributions
when flanked by any two pure magnetic words. -/
def Agrees (W : JointDistribution 2 Λ) (σ : Λ) (l : Fin k → Λ)
    (v : Fin k → RealTime.Label) : Prop :=
  ∀ n m : ℕ,
    W (n+(k+m)) (Fin.append (fun _ : Fin n => σ) (Fin.append l (fun _ : Fin m => σ))) =
      D.wightman M (n+(k+m))
        (Fin.append (fun _ : Fin n => none) (Fin.append v (fun _ : Fin m => none)))

variable (hY : ExtendsStress (D.joint M) J σ τ W)

private theorem const_join {α : Type*} {n k m : ℕ} (c : α) :
    Fin.append (fun _ : Fin n => c)
      (Fin.append (fun _ : Fin k => c) (fun _ : Fin m => c)) = fun _ => c := by
  funext i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]
  | right i =>
    rw [Fin.append_right]
    cases i using Fin.addCases <;> simp

include hY in
theorem agrees_magnetic (k : ℕ) :
    Agrees D M W σ (fun _ : Fin k => σ) (fun _ => none) := by
  intro n m
  rw [const_join, const_join]
  exact magnetic_agreement hY.represents (D.joint_represents M) hY.magnetic _

include hY in
theorem agrees_stress (i j : Fin 3) :
    Agrees D M W σ (fun _ : Fin 1 => τ i j) (fun _ => stressLabel i j) :=
  single_agreement hY.regular hY.represents (D.joint_regular M) (D.joint_represents M)
    hY.scalar (show (D.joint M).adjoint none = none from rfl) hY.magnetic (hY.stress i j)

/-- No additional covariance, energy or regularity of an external
operator is used after the common continuation has been constructed. -/
theorem extension_matrix (hK : Reads W K)
    {l : Fin k → Λ} {v : Fin k → RealTime.Label} (he : Agrees D M W σ l v)
    {x : Config 2 k} {b : Fin (k+1) → ℝ} (hb : Between x (Equiv.refl _) b)
    (hab : b 0 < b (Fin.last k)) {L P : Block Λ}
    (hL : L.Before (b 0)) (hP : P.After (b (Fin.last k))) :
    let A := L ++ (Block.mk k l x ++ P)
    K A.size A.label A.x =
      ⟪Block.left hY.regular hY.represents (b 0) L,
        chainProduct (physicalLetter D M) v x b hb
          (Block.right hY.regular hY.represents (b (Fin.last k)) P)⟫_ℂ := by
  have hmid := block_between l hb
  have hσ (u : List RealTest) : J.vector (u.map fun f => (σ, JointField.complexify f)) =
      GNS.vector R u := (hY.magnetic u).trans (D.joint_original M u)
  refine (hK _ (Block.strict_append hL (hP.append hmid hab))).trans ?_
  refine Block.extend h hY.regular hY.represents hσ hY.scalar hY.spectral hab hmid _ ?_ hL hP
  intro n m Y Z hY' hZ
  have ht := Block.strict_append hY' (hZ.append hmid hab)
  rw [← ordered_read hY.spectral _ ht]
  change orderedValue (W (n+(k+m))
    (Fin.append (fun _ : Fin n => σ) (Fin.append l (fun _ : Fin m => σ))))
    (wickRotate (Fin.append Y (Fin.append x Z))) = _
  rw [he n m, physical_value D M _ (Fin.append Y (Fin.append x Z)) ht]
  exact actual_matrix D M v x b hb hY'.1 hY'.2 hZ.1 hZ.2

#check @physical_value
#print axioms physical_value
#check @block_between
#print axioms block_between
#check @agrees_magnetic
#print axioms agrees_magnetic
#check @agrees_stress
#print axioms agrees_stress
#check @extension_matrix
#print axioms extension_matrix

end StressTensor.IsingIII.OPE.Buffered.Tube
end
