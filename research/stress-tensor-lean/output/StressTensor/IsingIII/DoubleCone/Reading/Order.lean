module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Chain.Extension
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Physical
public import StressTensor.IsingIII.DoubleCone.Prefix.Wick

/-! Read the extended vacuum distribution in any interleaving for which
it agrees with the original one. A singleton mark may occupy any slot. -/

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

#check @Tube.agrees_stress
#check @Tube.magnetic_agreement
#check @Tube.physical_value
#check @RealTime.Kernel.value_ordered
#check @RealTime.Kernel.mixed_back

include hY hr in
theorem ordered {l : Fin n → Λ} (i j : Fin k → Fin 3)
    (e : Fin n ≃ Fin k ⊕ Fin m) (x : Config 2 k) (y : Config 2 m)
    (he : V n l = D.wightman M n (orderedLabels i j e))
    (ht : StrictMono fun a => Sum.elim x y (e a) 0) :
    K n l (fun a => Sum.elim x y (e a)) =
      RealTime.Kernel.mixed D M i j e (wickRotate (fun a => Sum.elim x y (e a))) := by
  let A := Tube.Block.mk n l (fun a => Sum.elim x y (e a))
  have hA : A.Strict := ht
  have hv := (hr A hA).trans (Tube.ordered_read hY.spectral A hA).symm
  change K n l (fun a => Sum.elim x y (e a)) = Tube.orderedValue (V n l) _ at hv
  rw [hv, he, Tube.physical_value D M _ _ ht, RealTime.Kernel.value_ordered]

include hℓ hT hY hr in
theorem ordered_kernel {l : Fin n → Λ} (i j : Fin k → Fin 3)
    (e : Fin n ≃ Fin k ⊕ Fin m) (x : Config 2 k) (y : Config 2 m)
    (he : V n l = D.wightman M n (orderedLabels i j e))
    (ht : StrictMono fun a => Sum.elim x y (e a) 0) :
    (∏ b, wickFactor (i b) (j b))⁻¹ * K n l (fun a => Sum.elim x y (e a)) =
      (T.kernel k m x y (fun b => Matrix.single (i b) (j b) 1) : ℂ) := by
  rw [ordered D M hY hr i j e x y he ht]
  exact RealTime.Kernel.mixed_back D M i j e hℓ hT x y ht

private theorem mark_append {α : Type*} (a b : α) (s : Fin (k+(1+m))) (hs : s.val = k) :
    (fun j => if j = s then a else b) =
      Fin.append (fun _ : Fin k => b)
        (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin m => b)) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left, ite_eq_right]
    intro h
    have he : j.val = k := (congrArg Fin.val h).trans hs
    exact j.isLt.ne he
  · rw [Fin.append_right]
    refine Fin.addCases (fun q => ?_) (fun q => ?_) j
    · rw [Fin.append_left, ite_eq_left]
      apply Fin.ext
      simp only [Fin.val_natAdd, Fin.val_castAdd, hs]
      omega
    · rw [Fin.append_right, ite_eq_right]
      intro h
      have he := congrArg Fin.val h
      simp only [Fin.val_natAdd, hs] at he
      omega

include hY in
theorem marked (s : Fin n) (i j : Fin 3) :
    V n (fun k => if k = s then τ i j else σ) =
      D.wightman M n (fun k => if k = s then stressLabel i j else none) := by
  obtain ⟨k,m,h₁,h₂⟩ : ∃ k m, n = k + (1+m) ∧ s.val = k :=
    ⟨s.val,n-s.val-1,by omega,rfl⟩
  subst n
  rw [mark_append _ _ s h₂, mark_append _ _ s h₂]
  exact Tube.agrees_stress D M hY i j k m

#check @ordered
#print axioms ordered
#check @ordered_kernel
#print axioms ordered_kernel
#check @marked
#print axioms marked

end StressTensor.IsingIII.DoubleCone.Reading
end
