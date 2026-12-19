module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Physical
import Mathlib.GroupTheory.Perm.Fin

/-! Give the new stress label the first slot, then permute the background
positions together with their labels. The comparison of currents is
needed only off the insertion set. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Flux

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff
open QFTInfra.WightmanAxiom
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open ConformalCharge (Generator)

variable {Λ : Type*} {W : JointDistribution 2 Λ} {K : SeparatedKernel Λ} {n : ℕ}
    {x : Config 2 n} {u : Point 2}

private theorem cons_reindex {E : Type*} (a : E) (w : Fin n → E) (e : Equiv.Perm (Fin n)) :
    (Fin.cons a w : Fin (n + 1) → E) ∘ Equiv.Perm.decomposeFin.symm (0, e) =
      Fin.cons a (w ∘ e) := by
  funext i
  cases i using Fin.cases <;> simp

theorem component_permutation (hK : IsContinuation W K) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (hx : Function.Injective x) (hu : u ∉ Set.range x)
    (e : Equiv.Perm (Fin n)) (i j : Fin 3) :
    stressComponent K τ (l ∘ e) (x ∘ e) u i j = stressComponent K τ l x u i j := by
  have h := hK.permutation _ (Fin.cons (τ i j) l) (Fin.cons u x)
    (Fin.cons_injective_iff.mpr ⟨hu, hx⟩) (Equiv.Perm.decomposeFin.symm (0, e))
  rw [cons_reindex, cons_reindex] at h
  rw [stressComponent, stressComponent, h]

/-- A permutation moves the distinguished label with its insertion.
At collisions the gradient of the chosen test vanishes locally. -/
theorem response_permutation (hK : IsContinuation W K) {τ : JointField.TensorLabel 2 Λ}
    (hreg : ∀ n (l : Fin n → Λ) (x : Config 2 n) (g : Generator),
      Function.Injective x → regular (Set.range x) (physical K τ l x g))
    (l : Fin n → Λ) (hx : Function.Injective x) (e : Equiv.Perm (Fin n)) (i : Fin n)
    (g : Generator) :
    response K τ n (l ∘ e) (x ∘ e) i g = response K τ n l x (e i) g := by
  have hy := hx.comp e.injective
  have hs (j : Fin n) : (slotTest x (e i) : Point 2 → ℝ) =ᶠ[𝓝 ((x ∘ e) j)]
      fun _ => if i = j then 1 else 0 := by
    simpa only [Function.comp_apply, Equiv.apply_eq_iff_eq] using slot_germ hx (e i) (e j)
  refine (slot_eq (hreg _ (l ∘ e) (x ∘ e) g hy) hy i (slot_compact x (e i)) hs).trans ?_
  refine integral_congr_ae (.of_forall fun v => ?_)
  by_cases hv : v ∈ Set.range x
  · obtain ⟨j, rfl⟩ := hv
    rw [density_zero _ (slot_germ hx (e i) j), density_zero _ (slot_germ hx (e i) j)]
  simp only [density, physical, component_permutation hK τ l hx hv e]

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
