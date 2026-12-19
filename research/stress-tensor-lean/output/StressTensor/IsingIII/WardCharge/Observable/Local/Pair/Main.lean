module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Pair.Word
public import StressTensor.IsingIII.WardCharge.Observable.Local.Contract.Window
import StressTensor.IsingIII.WardCharge.Observable.Local.Separation.Tensor
import Mathlib.Tactic.FinCases

/-! Transfer conservation and locality from individual field smearings
to the correlated adjacent pair. Relative windows then give the exact
local variation of the original ordered word. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Pair

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open StressTensor.IsingIII.OPE.Buffered.Tube
open scoped SchwartzMap InnerProductSpace

variable {m n : ℕ}

open QFTInfra.Foundation.Minkowski (Spacelike)

theorem decode_tensor (f : Fin 2 → Current.Test) :
    decode (SchwartzMap.productTensor f) = SCV.schwartzExternalProduct (f 0) (f 1) := by
  apply SchwartzMap.ext
  intro z
  rw [decode_apply, SchwartzMap.productTensor_apply, Fin.prod_univ_two]
  rfl

/-- To test a continuous functional inside an open set it suffices to
use compact product tests whose whole support rectangle lies in the set. -/
theorem vanish_of_products {U : Set Current.Pair} {L : Current.PairTest →L[ℂ] ℂ}
    (ho : IsOpen U)
    (hL : ∀ p q : Current.Test, HasCompactSupport ⇑p → HasCompactSupport ⇑q →
      (∀ x ∈ tsupport ⇑p, ∀ y ∈ tsupport ⇑q, (x,y) ∈ U) →
      L (SCV.schwartzExternalProduct p q) = 0)
    {G : Current.PairTest} (hc : HasCompactSupport ⇑G) (hs : tsupport ⇑G ⊆ U) :
    L G = 0 := by
  have ht : tsupport ⇑(encode G) = pairEquiv ⁻¹' tsupport ⇑G :=
    tsupport_comp_eq_preimage (⇑G) pairEquiv.toHomeomorph
  have he : HasCompactSupport ⇑(encode G) := by
    rw [HasCompactSupport, ht]
    exact pairEquiv.toHomeomorph.isCompact_preimage.mpr hc.isCompact
  rw [← decode_encode G]
  refine Separation.vanish_of_products (L := L.comp decode)
    (ho.preimage pairEquiv.continuous) ?_ he (ht.subset.trans (Set.preimage_mono hs))
  intro f hf h
  rw [ContinuousLinearMap.comp_apply, decode_tensor]
  refine hL _ _ (hf 0) (hf 1) fun x hx y hy => h ![x,y] ?_
  intro a
  fin_cases a
  · exact hx
  · exact hy

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    (hY : Y.IsRegular) (hW : Y.Represents W) (τ : JointField.TensorLabel 2 Λ)
    (ξ : H) (l : Fin n → Λ) (i : Fin n) (f : Fin n → Current.Test)
    (X : Point 2 → Fin 3 → ℂ)

/-- Conservation of the contracted commutator on the joint test space. -/
theorem conserved (ht : Y.ConservedTensor τ) (hX : Contract.Temperate X)
    (hK : Contract.Killing X) : Current.JointConserved (joint hY hW τ ξ l i f X) := by
  intro G hc
  let V := jointCLM hY hW τ ξ l i f X
  let L := (V 0).comp (derivative 0) - ∑ a : Fin 2, (V a.succ).comp (derivative a.succ)
  have he (g : Current.PairTest) : L g =
      joint hY hW τ ξ l i f X 0 (derivative 0 g) -
        ∑ a : Fin 2, joint hY hW τ ξ l i f X a.succ (derivative a.succ g) := by
    unfold L
    rw [sub_apply, sum_apply]
    rfl
  apply sub_eq_zero.mp
  suffices hz : L G = 0 from (he G).symm.trans hz
  refine vanish_of_products isOpen_univ ?_ hc (Set.subset_univ _)
  intro p q _ _ _
  rw [he]
  simp only [derivative_product, joint_product hY hW τ ξ l i f X hX]
  rw [Contract.tensor_conserved ht X hX hK q, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, map_sum, sub_self]

/-- No conditions on the spacetime separation of the spectator tests
are imposed. Only the two adjacent slots need to be spacelike. -/
theorem locality (hL : Y.IsLocal) (hX : Contract.Temperate X) :
    Current.JointLocal (joint hY hW τ ξ l i f X) := by
  intro G hc hs k
  let U := {z : Current.Pair | Spacelike (z.2 - z.1)}
  have ho : IsOpen U := by
    apply isOpen_lt continuous_const
    unfold Minkowski.square
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  rw [← jointCLM_apply]
  refine vanish_of_products ho ?_ hc (fun z hz => hs z hz)
  intro p q _ _ h
  rw [jointCLM_apply, joint_product hY hW τ ξ l i f X hX]
  dsimp only
  rw [(Contract.current_commute hL τ X k (l i) q p
    (fun y hy x hx => h x hx y hy)).eq, sub_self, map_zero]

variable {h h' : Current.Time} {η η' : Current.Space}

/-- Only the marked test needs compact support. -/
theorem relative_eq_fixed (ht : Y.ConservedTensor τ) (hL : Y.IsLocal)
    (hX : Contract.Temperate X) (hK : Contract.Killing X)
    (hf : HasCompactSupport ⇑(f i)) (hu : Current.Admissible {0} h η)
    (hv : Current.Admissible (tsupport ⇑(f i)) h' η') :
    joint hY hW τ ξ l i f X 0 (Current.relative (f i) h η) =
      joint hY hW τ ξ l i f X 0 (Current.fixed (f i) h' η') :=
  Current.relative_eq_fixed (conserved hY hW τ ξ l i f X ht hX hK)
    (locality hY hW τ ξ l i f X hL hX) hf hu hv

theorem relative_variation (ht : Y.ConservedTensor τ) (hL : Y.IsLocal)
    (hX : Contract.Temperate X) (hK : Contract.Killing X)
    (hf : HasCompactSupport ⇑(f i)) (hu : Current.Admissible {0} h η)
    (hv : Current.Admissible (tsupport ⇑(f i)) h' η') :
    Complex.I * joint hY hW τ ξ l i f X 0 (Current.relative (f i) h η) =
      let A := fun s => Y.act (l s) (f s)
      let Q := Contract.current (fun a j => Y.act (τ a j)) X 0 (Current.window h' η')
      ⟪ξ, ((List.ofFn (Function.update A i (variation Q (A i)))).prod Y.vacuum).val⟫_ℂ := by
  rw [relative_eq_fixed hY hW τ ξ l i f X ht hL hX hK hf hu hv]
  exact fixed_variation hY hW τ ξ l i f X hX h' η'

/-- Testing against every left vector identifies the vector of the
correlated relative window with a word on the original common domain. -/
theorem relative_variation_vector (ht : Y.ConservedTensor τ) (hL : Y.IsLocal)
    (hX : Contract.Temperate X) (hK : Contract.Killing X)
    (hf : HasCompactSupport ⇑(f i)) (hu : Current.Admissible {0} h η)
    (hv : Current.Admissible (tsupport ⇑(f i)) h' η') :
    Complex.I • (∑ j,
      (distribution hY hW ((slot false i).insertNth (τ 0 j) l)
        (lift false i f (weight X j (Current.relative (f i) h η))) -
      distribution hY hW ((slot true i).insertNth (τ 0 j) l)
        (lift true i f (weight X j (Current.relative (f i) h η))))) =
      let A := fun s => Y.act (l s) (f s)
      let Q := Contract.current (fun a j => Y.act (τ a j)) X 0 (Current.window h' η')
      ((List.ofFn (Function.update A i (variation Q (A i)))).prod Y.vacuum).val := by
  apply ext_inner_left ℂ
  intro u
  rw [inner_smul_right, inner_sum, ← joint_apply]
  exact relative_variation hY hW τ u l i f X ht hL hX hK hf hu hv

end StressTensor.IsingIII.WardCharge.Observable.Local.Pair
end
