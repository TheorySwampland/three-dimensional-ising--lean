module

public import UniqueCFT.Conformal.Radial.ProductState
public import UniqueCFT.Conformal.Radial.ProductLocal

/-! One-factor replacement in a finite product. When each factor
has the same pairings against the common exterior of its old and
new supports, every other factor is a permissible exterior test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : FieldLaw}
    {f g : ι → Ambient μ} {U : ι → Set (Point 2)}

theorem integralProduct_erase (i : ι) {x : Ambient μ}
    (hx : x =ᵐ[μ.toMeasure] (fun ω => ∏ j ∈ Finset.univ.erase i, f j ω)) :
    integralProduct f = ⟪f i,x⟫ := by
  rw [integralProduct,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx] with ω hω
  rw [hω,Real.inner_apply]
  exact (Finset.mul_prod_erase Finset.univ (fun j => f j ω) (Finset.mem_univ i)).symm

omit [DecidableEq ι] in
private theorem replace_index (i : ι) (hf : ∀ j, Bounded (f j))
    (hu : ∀ j, i ≠ j → f j ∈ localSpace μ (U i)) (hh : ∀ j, i ≠ j → f j = g j)
    (h : ∀ x ∈ localSpace μ (U i), ⟪f i,x⟫ = ⟪g i,x⟫) :
    integralProduct f = integralProduct g := by
  classical
  obtain ⟨x,hx,hl⟩ := bounded_product (Finset.univ.erase i) f hf
  have hmem : x ∈ localSpace μ (U i) := hl _ fun j hj => hu j (Finset.mem_erase.mp hj).1.symm
  refine (integralProduct_erase i hx).trans ((h x hmem).trans (integralProduct_erase i ?_).symm)
  refine hx.trans (Eventually.of_forall fun ω => ?_)
  exact Finset.prod_congr rfl fun j hj => by rw [hh j (Finset.mem_erase.mp hj).1.symm]

theorem integralProduct_exchange (hf : ∀ i, Bounded (f i)) (hg : ∀ i, Bounded (g i))
    (hf' : ∀ i j, i ≠ j → f j ∈ localSpace μ (U i))
    (hg' : ∀ i j, i ≠ j → g j ∈ localSpace μ (U i))
    (h : ∀ i, ∀ x ∈ localSpace μ (U i), ⟪f i,x⟫ = ⟪g i,x⟫) :
    integralProduct f = integralProduct g := by
  let mix (s : Finset ι) (i : ι) := if i ∈ s then g i else f i
  have hh (s : Finset ι) : integralProduct f = integralProduct (mix s) := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      refine ih.trans (replace_index (U := U) i ?_ ?_ ?_ ?_)
      · intro j
        unfold mix
        split
        · exact hg _
        · exact hf _
      · intro j hj
        unfold mix
        split
        · exact hg' _ _ hj
        · exact hf' _ _ hj
      · intro j hj
        simp [mix,hj.symm]
      · simpa [mix,hi] using h i
  simpa [mix] using hh Finset.univ

end UniqueCFT.Radial
end
