module

public import StressTensor.IsingIII.DoubleCone.Special.Group

/-! Local differentiation on a displaced cone via the translated
magnetic word. Each replacement still lies in the same cone. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Special

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT UniqueCFT.GNS.Spectrum
open FieldIdentity (LocalWord)
open scoped Topology ContDiff InnerProductSpace SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {a r : ℝ} {i : Fin 3}
    {O P : Set (Point 2)} {x y : Point 2} {f : RealTest}
    {F : Fin n → RealTest} {G : Fin m → RealTest}

open WardCharge.Observable.Local (generatorGraph mem_generatorGraph generatorGraph_iff_pairing
  derivative_of_total_pairing)
variable (hσ : IsMagneticCFTLimit ν z μ R Δ)

theorem update_local (Δ : ℝ) (i : Fin 3) (a : ℝ) (hf : ∀ j, Window.Local O (F j))
    (k : Fin n) (j : Fin n) :
    Window.Local O (Function.update F k (tangent Δ i a (F k) (hf k).1) j) := by
  by_cases he : j = k
  · subst j
    rw [Function.update_self]
    exact tangent_local _ _ _ (hf k)
  rw [Function.update_of_ne he]
  exact hf j

theorem chart_response (hr : 0 < r) (i : Fin 3) (hf : ∀ j, Window.Local (region r a) (F j)) :
    chartUnitary hσ r a (response R Δ i a F (fun j => (hf j).1)) =
      ∑ j, state R (Function.update (push Δ r a ∘ F) j
        (GNS.testDerivative (r⁻¹ • direction i) (push Δ r a (F j)))) := by
  unfold response
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chart_word hσ hr (update_local Δ i a hf j)]
  apply congrArg (state R)
  funext k
  by_cases he : k = j
  · subst k
    rw [Function.update_self, Function.comp_apply, Function.update_self,
      push_derivative Δ hr i (hf j)]
  rw [Function.update_of_ne he, Function.comp_apply, Function.update_of_ne he]
  rfl

theorem local_derivative (hr : 0 < r) (i : Fin 3)
    (hf : ∀ j, Window.Local (region r a) (F j)) :
    HasDerivAt (fun t => (groupAt hσ i r a).U t (state R F))
      (response R Δ i a F (fun j => (hf j).1)) 0 := by
  let W := chartUnitary hσ r a
  have hd := GNS.hasDerivAt_vector_zero R (r⁻¹ • direction i) (push Δ r a ∘ F)
  have he := (W.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun t => W.symm ((GNS.timeGroup R (r⁻¹ • direction i)).U t (W (state R F)))) _ _
  rw [show W (state R F) = _ from chart_word hσ hr hf]
  refine he.congr_deriv ?_
  exact (congrArg W.symm (chart_response hσ hr i hf).symm).trans (W.symm_apply_apply _)

include hσ in
theorem skew_local (hr : 0 < r) (i : Fin 3) (hf : ∀ j, Window.Local (region r a) (F j))
    (hg : ∀ j, Window.Local (region r a) (G j)) :
    SkewAt R Δ i a (F := F) (G := G) (fun j => (hf j).1) (fun j => (hg j).1) :=
  (generatorGraph_iff_pairing (groupAt hσ i r a) _ _).mp
    ((mem_generatorGraph _ _ _).mpr (local_derivative hσ hr i hg))
    _ _ ((mem_generatorGraph _ _ _).mpr (local_derivative hσ hr i hf))

#check @update_local
#print axioms update_local
#check @chart_response
#print axioms chart_response
#check @local_derivative
#print axioms local_derivative
#check @skew_local
#print axioms skew_local

end StressTensor.IsingIII.DoubleCone.Special
end
