module

public import StressTensor.IsingIII.DoubleCone.Prefix.Tube

/-! Wick slice of a fixed magnetic prefix and either a pure magnetic word
or a single stress followed by magnetic letters. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Prefix

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT
open StressTensor.IsingIII.OPE.Buffered.Magnetic (Ordered vector)
open StressTensor.IsingIII.RealTime (Source)
open StressTensor.IsingIII.RealTime.Tube (PointC realPoint imagPart wickPoint)
open ComplexChart (wick)
open scoped InnerProductSpace Topology ContDiff

variable {l n k m : ℕ} {Y : Config 2 l} {X : Config 2 n} {z : ComplexConfig 2 n}
    {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {hσ : IsMagneticCFTLimit ν ζ μ R Δ} {ha : IsVanishingMesh a}

open RealTime (component phase)
open ComplexChart (factorC scaleC LC)
variable {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)

def magneticOrder (n : ℕ) : Fin n ≃ Fin 0 ⊕ Fin n :=
  (Equiv.emptySum _ _).symm

def stressOrder (n : ℕ) : Fin (n+1) ≃ Fin 1 ⊕ Fin n where
  toFun := Fin.cons (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by
    cases i using Fin.cases <;> simp
  right_inv i := by
    rcases i with i | i
    · fin_cases i
      rfl
    · simp

theorem magneticOrder_apply (i : Fin n) : magneticOrder n i = Sum.inr i := rfl
theorem stressOrder_zero (n : ℕ) : stressOrder n 0 = Sum.inl 0 := rfl
theorem stressOrder_succ (i : Fin n) : stressOrder n i.succ = Sum.inr i := by
  simp [stressOrder]

def magnetic (Y : Config 2 l) (z : ComplexConfig 2 n) : ℂ :=
  reading D M Fin.elim0 Fin.elim0 (magneticOrder n) Y z

def stress (Y : Config 2 l) (i j : Fin 3) (z : ComplexConfig 2 (n+1)) : ℂ :=
  reading D M ![i] ![j] (stressOrder n) Y z

theorem magnetic_bound (hY : Ordered Y) (n : ℕ) : Delay.TubeBound (magnetic (n := n) D M Y) :=
  reading_bound D M _ _ _ hY

theorem stress_bound (hY : Ordered Y) (i j : Fin 3) (n : ℕ) :
    Delay.TubeBound (stress (n := n) D M Y i j) :=
  reading_bound D M _ _ _ hY

theorem reading_wick (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C)
    (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m) (x : Config 2 k) (y : Config 2 m)
    (hY : Ordered Y) (hX : Ordered X) (hx : (fun t => Sum.elim x y (e t)) = X) :
    reading D M i j e Y (wick ∘ X) =
      (∏ v, phase (i v) (j v)) *
        (T.kernel k (l+m) x (Fin.append (negative Y) y) (fun v => component (i v) (j v)) : ℂ) := by
  have hz := (extend_config Y e x y).trans (congrArg (Fin.append (negative Y)) hx)
  have ht : StrictMono fun u => Sum.elim x (Fin.append (negative Y) y) (extend l e u) 0 := by
    change StrictMono (fun u => (fun t => Sum.elim x (Fin.append (negative Y) y)
      (extend l e t)) u 0)
    rw [hz]
    exact append_strict hY hX
  have he := RealTime.Kernel.mixed_back D M i j (extend l e) hℓ hT x
    (Fin.append (negative Y) y) ht
  rw [hz] at he
  have hp : ∏ v, phase (i v) (j v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [reading, attach_wick, ← he, mul_inv_cancel_left₀ hp]

theorem magnetic_wick (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C)
    (hY : Ordered Y) (hX : Ordered X) :
    magnetic D M Y (wick ∘ X) = (magneticKernel T.kernel (l+n) (Fin.append (negative Y) X) : ℂ) := by
  have he := reading_wick D M hℓ hT Fin.elim0 Fin.elim0 (magneticOrder n)
    Fin.elim0 X hY hX rfl
  rw [Fin.prod_univ_zero, one_mul, show
    (fun v : Fin 0 => component (Fin.elim0 v) (Fin.elim0 v)) = Fin.elim0
      from Subsingleton.elim _ _] at he
  exact he

theorem stress_wick (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C)
    (hY : Ordered Y) {X : Config 2 (n+1)} (hX : Ordered X) (i j : Fin 3) :
    stress D M Y i j (wick ∘ X) = phase i j *
      (T.kernel 1 (l+n) ![X 0] (Fin.append (negative Y) (fun t => X t.succ)) ![component i j] : ℂ) := by
  have he := reading_wick D M hℓ hT ![i] ![j] (stressOrder n) ![X 0] (fun t => X t.succ)
    hY hX (by funext t; cases t using Fin.cases <;> simp [stressOrder_zero, stressOrder_succ])
  rw [Fin.prod_univ_one, show (fun v : Fin 1 => component (![i] v) (![j] v)) =
    ![component i j] by funext v; fin_cases v; rfl] at he
  exact he

#check @magneticOrder_apply
#print axioms magneticOrder_apply
#check @stressOrder_zero
#print axioms stressOrder_zero
#check @stressOrder_succ
#print axioms stressOrder_succ
#check @magnetic_bound
#print axioms magnetic_bound
#check @stress_bound
#print axioms stress_bound
#check @reading_wick
#print axioms reading_wick
#check @magnetic_wick
#print axioms magnetic_wick
#check @stress_wick
#print axioms stress_wick

end StressTensor.IsingIII.DoubleCone.Prefix
end
