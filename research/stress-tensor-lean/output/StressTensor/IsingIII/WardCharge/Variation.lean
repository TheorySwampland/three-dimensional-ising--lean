module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward
public import UniqueCFT.Conformal.DistributionMoment
import StressTensor.Charge.Window.Test

/-! The Ward variation of a magnetic product window on configuration space.
For each slot the transport term is the divergence of a compact flux. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

open UniqueCFT (wardProduct contDiff_wardProduct)

variable {m : ℕ}

/-- Velocity induced on the joint configuration. -/
def motion (v : Fin 3 → RealTest) (y : Config 2 m) : Config 2 m :=
  fun i j => v j (y i)

/-- Coordinate direction for the j-th component of the i-th point. -/
def direction (i : Fin m) (j : Fin 3) : Config 2 m := Pi.single i (Pi.single j 1)

def flux (v : Fin 3 → RealTest) (f : Fin m → RealTest) (i : Fin m) (j : Fin 3)
    (y : Config 2 m) : ℝ := v j (y i) * wardProduct f y

theorem motion_eq_sum (v : Fin 3 → RealTest) (y : Config 2 m) :
    motion v y = ∑ i, ∑ j, v j (y i) • direction i j := by
  funext i j
  simp only [direction, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.sum_apply]
  simp [Pi.single_apply, motion, ite_apply]

theorem flux_smooth (v : Fin 3 → RealTest) (f : Fin m → RealTest) (i : Fin m) (j : Fin 3) :
    ContDiff ℝ ∞ (flux v f i j) :=
  ((v j).smooth'.comp (contDiff_apply ℝ _ i)).mul (contDiff_wardProduct f)

theorem flux_support (v : Fin 3 → RealTest) (f : Fin m → RealTest) (i : Fin m) (j : Fin 3) :
    tsupport (flux v f i j) ⊆ tsupport (wardProduct f) :=
  tsupport_mul_subset_right

private theorem product_update (f : Fin m → RealTest) (g : RealTest)
    (y : Config 2 m) (i : Fin m) :
    wardProduct (Function.update f i g) y =
      (∏ a ∈ Finset.univ.erase i, f a (y a)) * g (y i) := by
  have he : (fun a => Function.update f i g a (y a)) =
      Function.update (fun a => f a (y a)) i (g (y i)) := by
    funext a
    by_cases h : a = i <;> simp [h]
  rw [wardProduct, he, Finset.prod_update_of_mem (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase, mul_comm]

private theorem derivative_slot (f : Fin m → RealTest) (i : Fin m) (j : Fin 3)
    (y : Config 2 m) :
    fderiv ℝ (wardProduct f) y (direction i j) =
      (∏ a ∈ Finset.univ.erase i, f a (y a)) * fderiv ℝ (f i) (y i) (Pi.single j 1) := by
  have hf (a : Fin m) : HasFDerivAt (fun z : Config 2 m => f a (z a))
      ((fderiv ℝ (f a) (y a)).comp (ContinuousLinearMap.proj a)) y :=
    (f a).differentiable.differentiableAt.hasFDerivAt.comp y (hasFDerivAt_apply a y)
  unfold wardProduct
  rw [fderiv_finsetProd (𝕜 := ℝ) (u := Finset.univ) (x := y)
    (g := fun a (z : Config 2 m) => f a (z a)) (fun a _ => (hf a).differentiableAt),
    sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [(hf i).fderiv]
    simp [direction]
  · intro a _ ha
    rw [(hf a).fderiv]
    simp [direction, Pi.single_eq_of_ne ha]

private theorem derivative_flux (v : Fin 3 → RealTest) (f : Fin m → RealTest)
    (i : Fin m) (j : Fin 3) (y : Config 2 m) :
    fderiv ℝ (flux v f i j) y (direction i j) =
      (∏ a ∈ Finset.univ.erase i, f a (y a)) *
        fderiv ℝ (fun u => v j u * f i u) (y i) (Pi.single j 1) := by
  let g := SchwartzMap.smulLeftCLM ℝ (v j) (f i)
  have hg : (g : Point 2 → ℝ) = fun u => v j u * f i u := by
    funext u
    unfold g
    rw [SchwartzMap.smulLeftCLM_apply_apply (v j).hasTemperateGrowth,
      smul_eq_mul]
  have he : flux v f i j = wardProduct (Function.update f i g) := by
    funext z
    rw [flux, product_update, hg, wardProduct,
      ← Finset.prod_erase_mul Finset.univ (fun a => f a (z a)) (Finset.mem_univ i)]
    ring
  rw [he, derivative_slot, Function.update_self, hg]
  congr 1
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]

/-- The variation is local in each magnetic slot. No separation of the
time coordinates is used. -/
theorem product_variation (Δ : ℝ) (v : Fin 3 → RealTest) (f : Fin m → RealTest)
    (i : Fin m) (y : Config 2 m) :
    wardProduct (Function.update f i (wardTest Δ v (f i))) y =
      -(∑ j, fderiv ℝ (flux v f i j) y (direction i j)) +
        Δ / 3 * divergence v (y i) * wardProduct f y := by
  rw [product_update, Charge.Window.ward_apply, wardProduct,
    ← Finset.prod_erase_mul Finset.univ (fun a => f a (y a)) (Finset.mem_univ i)]
  simp only [derivative_flux, ← Finset.mul_sum]
  ring

/-- Neither the derivatives nor the multiplication terms enlarge the
joint support. This also covers products with an identically zero factor. -/
theorem variation_support (Δ : ℝ) (v : Fin 3 → RealTest) (f : Fin m → RealTest)
    (i : Fin m) :
    tsupport (wardProduct (Function.update f i (wardTest Δ v (f i)))) ⊆
      tsupport (wardProduct f) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  have hz (j : Fin 3) := fderiv_of_notMem_tsupport ℝ (show y ∉ tsupport (flux v f i j) from
    fun h => hn (flux_support _ _ _ _ h))
  apply hy
  simp only [product_variation, hz, zero_apply, Finset.sum_const_zero, neg_zero,
    image_eq_zero_of_notMem_tsupport hn, mul_zero, add_zero]

end StressTensor.IsingIII.WardCharge
end
