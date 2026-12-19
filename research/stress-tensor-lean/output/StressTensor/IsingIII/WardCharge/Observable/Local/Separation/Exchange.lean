module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Separation.Order
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Extend adjacent commutation from product tests to arbitrary compact
joint tests supported in the open set of spacelike separated pairs. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Separation

open Filter Set Metric QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open scoped Topology SchwartzMap InnerProductSpace

variable {n : ℕ}

/-- The new coordinate is at k in the input and at j in the result. -/
def relocate (j k : Fin (n+1)) : Config 2 (n+1) ≃L[ℝ] Config 2 (n+1) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun y => j.insertNth (y k) (y ∘ k.succAbove)
    invFun := fun x => k.insertNth (x j) (x ∘ j.succAbove)
    left_inv := fun y => by
      simp only [Fin.insertNth_apply_same,Fin.insertNth_comp_succAbove]
      exact Fin.insertNth_self_removeNth k y
    right_inv := fun y => by
      simp only [Fin.insertNth_apply_same,Fin.insertNth_comp_succAbove]
      exact Fin.insertNth_self_removeNth j y
    map_add' := fun x y => by
      funext p
      cases p using Fin.succAboveCases j <;> simp
    map_smul' := fun c x => by
      funext p
      cases p using Fin.succAboveCases j <;> simp }

theorem relocate_apply (j k : Fin (n+1)) (y : Config 2 (n+1)) :
    relocate j k y = j.insertNth (y k) (y ∘ k.succAbove) := rfl

def reorder (j k : Fin (n+1)) : Test 2 (n+1) →L[ℂ] Test 2 (n+1) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (relocate j k)

theorem reorder_apply (j k : Fin (n+1)) (φ : Test 2 (n+1)) (y : Config 2 (n+1)) :
    reorder j k φ y = φ (relocate j k y) := rfl

theorem reorder_tensor (j k : Fin (n+1)) (f : Fin (n+1) → 𝓢(Point 2, ℂ)) :
    reorder j k (SchwartzMap.productTensor f) =
      SchwartzMap.productTensor (k.insertNth (f j) (f ∘ j.succAbove)) := by
  apply SchwartzMap.ext
  intro y
  rw [reorder_apply,relocate_apply,SchwartzMap.productTensor_apply,SchwartzMap.productTensor_apply,
    Fin.prod_univ_succAbove _ j,Fin.prod_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.comp_apply]

private theorem separated_pair (i : Fin n) (f : Fin (n+1) → 𝓢(Point 2, ℂ))
    (hn : SchwartzMap.productTensor f ≠ 0)
    (hs : ∀ x : Config 2 (n+1), (∀ j, x j ∈ tsupport ⇑(f j)) →
      Minkowski.Spacelike (x i.castSucc - x i.succ)) :
    ∀ u ∈ tsupport ⇑(f i.castSucc), ∀ v ∈ tsupport ⇑(f i.succ),
      Minkowski.Spacelike (u - v) := by
  have hex : ∃ x, SchwartzMap.productTensor f x ≠ 0 := by
    by_contra! h
    exact hn (SchwartzMap.ext h)
  obtain ⟨x,hx⟩ := hex
  rw [SchwartzMap.productTensor_apply] at hx
  have hx' (j : Fin (n+1)) : x j ∈ tsupport ⇑(f j) :=
    subset_tsupport _ fun h => hx (Finset.prod_eq_zero (Finset.mem_univ j) h)
  intro u hu v hv
  let y := Function.update (Function.update x i.succ v) i.castSucc u
  have h (j : Fin (n+1)) : y j ∈ tsupport ⇑(f j) := by
    by_cases h₁ : j = i.castSucc
    · subst j
      simpa only [y,Function.update_self] using hu
    rw [show y j = Function.update x i.succ v j from Function.update_of_ne h₁ _ _]
    by_cases h₂ : j = i.succ
    · subst j
      simpa only [Function.update_self] using hv
    rw [Function.update_of_ne h₂]
    exact hx' j
  simpa only [y,Function.update_self,Function.update_of_ne (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne'] using hs y h

variable {E Label : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E Label} {W : JointDistribution 2 Label}

theorem exchange (hJ : J.IsLocal) (hw : J.Represents W)
    (i : Fin n) (b : Label) (l : Fin n → Label)
    {φ : Test 2 (n+1)} (hc : HasCompactSupport ⇑φ)
    (hs : ∀ x ∈ tsupport ⇑φ, Minkowski.Spacelike (x i.castSucc - x i.succ)) :
    W (n+1) (i.castSucc.insertNth b l) φ =
      W (n+1) (i.succ.insertNth b l) (reorder i.castSucc i.succ φ) := by
  let U := {x : Config 2 (n+1) | Minkowski.Spacelike (x i.castSucc - x i.succ)}
  have ho : IsOpen U := by
    apply isOpen_lt continuous_const
    unfold Minkowski.square
    simp only [Matrix.mulVec,dotProduct]
    fun_prop
  let L := W (n+1) (i.castSucc.insertNth b l) -
    (W (n+1) (i.succ.insertNth b l)).comp (reorder i.castSucc i.succ)
  apply sub_eq_zero.mp
  change L φ = 0
  refine vanish_of_products ho (fun f _ h => ?_) hc (fun x hx => hs x hx)
  by_cases hn : SchwartzMap.productTensor f = 0
  · rw [hn,map_zero]
  have hp : ∀ x ∈ tsupport ⇑(f i.castSucc), ∀ y ∈ tsupport ⇑((f ∘ i.castSucc.succAbove) i),
      Minkowski.Spacelike (x - y) := by
    rw [Function.comp_apply,Fin.succAbove_castSucc_self]
    exact separated_pair i f hn h
  have he := adjacent hJ hw i b l _ _ hp
  have hi : (i.castSucc.insertNth (f i.castSucc) (f ∘ i.castSucc.succAbove) :
      Fin (n+1) → 𝓢(Point 2, ℂ)) = f := Fin.insertNth_self_removeNth _ _
  rw [hi] at he
  change W _ _ (SchwartzMap.productTensor f) - W _ _ (reorder i.castSucc i.succ (SchwartzMap.productTensor f)) = 0
  rw [reorder_tensor,he,sub_self]

end StressTensor.IsingIII.WardCharge.Observable.Local.Separation
end
