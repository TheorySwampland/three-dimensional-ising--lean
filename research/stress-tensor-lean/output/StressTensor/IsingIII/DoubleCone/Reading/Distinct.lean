module

public import StressTensor.IsingIII.DoubleCone.Reading.Order
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Glue.Time

/-! Sort only the vacuum product. The species coordinates handed to the
mixed kernel remain in their original order, even for a stress in a middle slot. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Reading

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily JointField JointDistribution)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (ExtendsStress IsContinuation SeparatedKernel stressLabel orderedLabels stressComponent wickFactor)
open UniqueCFT
open StressTensor.IsingIII.OPE.Buffered
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {mesh : ℕ → ℝ} {p : NormalizationTest}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh mesh}
    {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ} {k m n : ℕ}
    {Λ : Type*} {Y : JointField 2 (GNS.space R) Λ} {σ : Λ} {τ : JointField.TensorLabel 2 Λ}
    {V : JointDistribution 2 Λ} {K : SeparatedKernel Λ}
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hY : ExtendsStress (D.joint M) Y σ τ V) (hK : IsContinuation V K) (hr : Tube.Reads V K)

#check @Tube.sort_time
#check @Fin.cons_injective_iff

theorem injective_of_time {x : Config 2 n} (ht : Function.Injective fun a => x a 0) :
    Function.Injective x := fun _ _ he => ht (congrFun he 0)

private theorem cons_permute {α : Type*} (a b : α) (π : Equiv.Perm (Fin (n+1))) :
    (Fin.cons a (fun _ : Fin n => b) : Fin (n+1) → α) ∘ π =
      fun k => if k = π.symm 0 then a else b := by
  have he (k : Fin (n+1)) :
      (Fin.cons a (fun _ : Fin n => b) : Fin (n+1) → α) k = if k = 0 then a else b := by
    cases k using Fin.cases <;> simp
  funext k
  simp only [Function.comp_apply, he, π.eq_symm_apply]

private theorem stress_config (u : Point 2) (x : Config 2 n) :
    (fun a => Sum.elim ![u] x (Prefix.stressOrder n a)) = Fin.cons u x := by
  funext a
  cases a using Fin.cases <;> simp [Prefix.stressOrder_zero,Prefix.stressOrder_succ]

private theorem stress_labels (i j : Fin 3) :
    orderedLabels ![i] ![j] (Prefix.stressOrder n) =
      Fin.cons (stressLabel i j) (fun _ => none) := by
  funext a
  cases a using Fin.cases <;>
    simp [orderedLabels, Prefix.stressOrder_zero, Prefix.stressOrder_succ]

include hY in
theorem stress_agreement (π : Equiv.Perm (Fin (n+1))) (i j : Fin 3) :
    V (n+1) (Fin.cons (τ i j) (fun _ => σ) ∘ π) =
      D.wightman M (n+1) (orderedLabels ![i] ![j] (π.trans (Prefix.stressOrder n))) := by
  change _ = D.wightman M (n+1) (orderedLabels ![i] ![j] (Prefix.stressOrder n) ∘ π)
  rw [stress_labels, cons_permute, cons_permute]
  exact marked D M hY (π.symm 0) i j

include hℓ hT hY hK hr

theorem magnetic_distinct (x : Config 2 n) (ht : Function.Injective fun a => x a 0) :
    K n (fun _ => σ) x = (T.kernel 0 n ![] x ![] : ℂ) := by
  obtain ⟨π,hπ⟩ := Tube.sort_time x ht
  let e := π.trans (Prefix.magneticOrder n)
  have he : V n (fun _ => σ) = D.wightman M n (orderedLabels Fin.elim0 Fin.elim0 e) :=
    Tube.magnetic_agreement hY.represents (D.joint_represents M) hY.magnetic n
  have hv := ordered_kernel D M hℓ hT hY hr Fin.elim0 Fin.elim0 e ![] x he hπ
  rw [Fin.prod_univ_zero, inv_one, one_mul, show
    (fun v : Fin 0 => Matrix.single (Fin.elim0 v) (Fin.elim0 v) (1 : ℝ) : Fin 0 → Tensor) =
      ![] from Subsingleton.elim _ _] at hv
  rw [← hK.permutation n (fun _ => σ) x (injective_of_time ht) π]
  exact hv

theorem stress_distinct (x : Config 2 n) (u : Point 2)
    (ht : Function.Injective fun a => (Fin.cons u x : Config 2 (n+1)) a 0) (i j : Fin 3) :
    stressComponent K τ (fun _ => σ) x u i j =
      (T.kernel 1 n ![u] x ![Matrix.single i j 1] : ℂ) := by
  obtain ⟨π,hπ⟩ := Tube.sort_time _ ht
  let e := π.trans (Prefix.stressOrder n)
  have he : (fun a => Sum.elim ![u] x (e a)) = (Fin.cons u x : Config 2 (n+1)) ∘ π :=
    congrArg (· ∘ π) (stress_config u x)
  have hs : StrictMono (fun a => Sum.elim ![u] x (e a) 0) := by
    change StrictMono (fun a => (fun l => Sum.elim ![u] x (e l)) a 0)
    rw [he]
    exact hπ
  have hv := ordered_kernel D M hℓ hT hY hr ![i] ![j] e ![u] x
    (stress_agreement D M hY π i j) hs
  rw [he, hK.permutation _ _ _ (injective_of_time ht), Fin.prod_univ_one,
    show (fun v : Fin 1 => Matrix.single (![i] v) (![j] v) (1 : ℝ) : Fin 1 → Tensor) =
      ![Matrix.single i j 1] by funext v; fin_cases v; rfl] at hv
  exact hv

#check @injective_of_time
#print axioms injective_of_time
#check @stress_agreement
#print axioms stress_agreement
#check @magnetic_distinct
#print axioms magnetic_distinct
#check @stress_distinct
#print axioms stress_distinct

end StressTensor.IsingIII.DoubleCone.Reading
end
