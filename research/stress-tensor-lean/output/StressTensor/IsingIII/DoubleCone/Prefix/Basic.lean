module

public import StressTensor.IsingIII.DoubleCone.Gram
public import StressTensor.IsingIII.DoubleCone.Delay.Transport
public import StressTensor.IsingIII.RealTime.Kernel.Mixed

/-! A fixed Euclidean prefix turns the vacuum kernels into matrix
elements with a magnetic point word on the left. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Prefix

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open StressTensor.IsingIII.OPE.Buffered.Magnetic (Ordered vector)
open StressTensor.IsingIII.RealTime (Source)
open StressTensor.IsingIII.RealTime.Tube (PointC realPoint imagPart wickPoint)
open ComplexChart (wick)
open scoped InnerProductSpace Topology ContDiff

variable {l n k m : ℕ} {Y : Config 2 l} {X : Config 2 n} {z : ComplexConfig 2 n}
    {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {hσ : IsMagneticCFTLimit ν ζ μ R Δ} {ha : IsVanishingMesh a}

/-- The negative-time bra is reflected and read in reverse order. -/
def negative (Y : Config 2 l) : Config 2 l := fun i => theta (Y i.rev)

def attach (Y : Config 2 l) (z : ComplexConfig 2 n) : ComplexConfig 2 (l+n) :=
  Fin.append (wick ∘ negative Y) z

theorem negative_time (Y : Config 2 l) (i : Fin l) : negative Y i 0 = -Y i.rev 0 := rfl

theorem negative_lt (hY : Ordered Y) (i : Fin l) : negative Y i 0 < 0 :=
  neg_lt_zero.mpr (hY.1 i.rev)

theorem negative_strict (hY : Ordered Y) : StrictMono (fun i => negative Y i 0) := by
  intro i j hij
  exact neg_lt_neg (hY.2 (Fin.rev_lt_rev.mpr hij))

theorem negative_h (Y : Config 2 l) : negative (h ∘ Y) = h ∘ negative Y :=
  funext fun i => (h_theta (Y i.rev)).symm

theorem negative_weight (Y : Config 2 l) (Δ : ℝ) :
    pointWeight Δ (negative Y) = pointWeight Δ Y := by
  simp only [pointWeight, negative, euclideanScale_theta]
  exact Equiv.prod_comp (Fin.revPerm (n := l)) (fun i => euclideanScale (Y i) ^ Δ)

theorem wickPoint_eq (x : Point 2) : wickPoint x = wick x := by
  funext i
  fin_cases i <;> simp [wickPoint, wick]

theorem wickRotate_eq (X : Config 2 n) : wickRotate X = wick ∘ X :=
  funext fun i => wickPoint_eq (X i)

theorem attach_wick (Y : Config 2 l) (X : Config 2 n) :
    attach Y (wick ∘ X) = wickRotate (Fin.append (negative Y) X) := by
  rw [wickRotate_eq]
  funext i
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp [attach]

theorem adjacent {P : Fin (l+n) → Fin (l+n) → Prop}
    (left : ∀ i j : Fin l, i.val + 1 = j.val → P (i.castAdd n) (j.castAdd n))
    (right : ∀ i j : Fin n, i.val + 1 = j.val → P (i.natAdd l) (j.natAdd l))
    (middle : ∀ (i : Fin l) (j : Fin n), i.val + 1 = l → j.val = 0 →
      P (i.castAdd n) (j.natAdd l)) (i j : Fin (l+n)) (hij : i.val+1=j.val) : P i j := by
  induction i using Fin.addCases <;> induction j using Fin.addCases
  all_goals simp only [Fin.val_castAdd, Fin.val_natAdd] at hij
  · exact left _ _ (by omega)
  · exact middle _ _ (by omega) (by omega)
  · omega
  · exact right _ _ (by omega)

theorem append_strict (hY : Ordered Y) (hX : Ordered X) :
    StrictMono (fun i => Fin.append (negative Y) X i 0) := by
  intro i j hij
  induction i using Fin.addCases <;> induction j using Fin.addCases
  all_goals simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hij
  · simp only [Fin.append_left]
    exact negative_strict hY (Fin.lt_def.mpr (by omega))
  · simp only [Fin.append_left, Fin.append_right]
    exact (negative_lt hY _).trans (hX.1 _)
  · omega
  · simp only [Fin.append_right]
    exact hX.2 (Fin.lt_def.mpr (by omega))

/-- Add l magnetic positions on the left of a mixed word. The stress
labels are left unchanged. -/
def extend (l : ℕ) (e : Fin n ≃ Fin k ⊕ Fin m) : Fin (l+n) ≃ Fin k ⊕ Fin (l+m) :=
  (finSumFinEquiv : Fin l ⊕ Fin n ≃ Fin (l+n)).symm.trans <|
    (Equiv.sumCongr (Equiv.refl _) e).trans <|
    (Equiv.sumAssoc _ _ _).symm.trans <|
    (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans <|
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)

theorem extend_left (e : Fin n ≃ Fin k ⊕ Fin m) (i : Fin l) :
    extend l e (i.castAdd n) = Sum.inr (i.castAdd m) := by simp [extend]

theorem extend_right (e : Fin n ≃ Fin k ⊕ Fin m) (i : Fin n) (l : ℕ) :
    extend l e (i.natAdd l) = Sum.map id (Fin.natAdd l) (e i) := by
  cases he : e i <;> simp [extend, he]

theorem extend_config (Y : Config 2 l) (e : Fin n ≃ Fin k ⊕ Fin m)
    (x : Config 2 k) (y : Config 2 m) :
    (fun i => Sum.elim x (Fin.append (negative Y) y) (extend l e i)) =
      Fin.append (negative Y) (fun i => Sum.elim x y (e i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [extend_left]
  · rw [extend_right, Fin.append_right]
    cases e j <;> simp

#check @negative_strict
#print axioms negative_strict
#check @negative_h
#print axioms negative_h
#check @negative_weight
#print axioms negative_weight
#check @attach_wick
#print axioms attach_wick
#check @adjacent
#print axioms adjacent
#check @append_strict
#print axioms append_strict
#check @extend_left
#print axioms extend_left
#check @extend_right
#print axioms extend_right
#check @extend_config
#print axioms extend_config

end StressTensor.IsingIII.DoubleCone.Prefix
end
