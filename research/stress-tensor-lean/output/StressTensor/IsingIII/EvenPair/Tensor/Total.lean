module

public import StressTensor.IsingIII.EvenPair.Tensor.Pair

/-! A closed linear condition on the joint record can be tested on
multiplications of the two local spaces, including unbounded readings. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Tensor

open Filter Set MeasureTheory UniqueCFT UniqueCFT.Coupling UniqueCFT.Radial
open UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {μ : FieldLaw} {U V U' V' : Set (Point 2)} {C D : ℝ}

namespace Comparison

variable (h : Comparison μ U V C)
include h

theorem le_of_pair {S : Submodule ℝ (Ambient μ)} [S.HasOrthogonalProjection]
    (hp : ∀ f g, (h.pair f g).val ∈ S) : localSpace μ (U ∪ V) ≤ S := by
  rw [localSpace, h.field_union]
  refine lpMeas_le_of_pi (sup_le (localField_le U) (localField_le V))
    Entropy.Planar.generate_intersections Entropy.Planar.pi_intersections
    ⟨univ,univ,MeasurableSet.univ,MeasurableSet.univ,inter_univ _⟩ ?_
  rintro _ ⟨s,t,hs,ht,rfl⟩ hst
  let f : localSpace μ U := ⟨indicatorConstLp 2 (localField_le U s hs)
    (measure_ne_top μ.toMeasure s) (1 : ℝ), mem_lpMeas_indicatorConstLp (localField_le U) hs _⟩
  let g : localSpace μ V := ⟨indicatorConstLp 2 (localField_le V t ht)
    (measure_ne_top μ.toMeasure t) (1 : ℝ), mem_lpMeas_indicatorConstLp (localField_le V) ht _⟩
  have hf : f.val =ᵐ[μ.toMeasure] s.indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn (hs := localField_le U s hs) (hμs := measure_ne_top μ.toMeasure s)
  have hg : g.val =ᵐ[μ.toMeasure] t.indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn (hs := localField_le V t ht) (hμs := measure_ne_top μ.toMeasure t)
  have he : (h.pair f g).val =
      indicatorConstLp 2 hst (measure_ne_top μ.toMeasure _) (1 : ℝ) := by
    apply Lp.ext
    refine (h.pair_ae f g).trans (EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm)
    filter_upwards [hf,hg] with ω he₁ he₂
    rw [he₁,he₂]
    by_cases h₁ : ω ∈ s <;> by_cases h₂ : ω ∈ t <;> simp [h₁,h₂]
  exact he ▸ hp f g

/-- Closed-set induction on real products in the joint local space. -/
theorem induction {P : localSpace μ (U ∪ V) → Prop} (hc : IsClosed {x | P x})
    (hp : ∀ f g, P (h.pair f g)) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ c : ℝ, ∀ x, P x → P (c • x))
    (w : localSpace μ (U ∪ V)) : P w := by
  let S : Submodule ℝ (localSpace μ (U ∪ V)) :=
    { carrier := {x | P x}
      zero_mem' := hz
      add_mem' := fun {x y} => ha x y
      smul_mem' := fun c {x} => hs c x }
  let T := S.map (localSpace μ (U ∪ V)).subtype
  have ht : IsClosed (T : Set (Ambient μ)) :=
    (closed_localSpace μ _).isClosedMap_subtypeVal _ hc
  let : CompleteSpace T := ht.completeSpace_coe
  have hT : localSpace μ (U ∪ V) ≤ T := h.le_of_pair fun f g => ⟨_, hp f g, rfl⟩
  obtain ⟨z,hz',he⟩ := hT w.property
  have he' : z = w := Subtype.ext he
  exact he' ▸ (show P z from hz')

theorem ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : localSpace μ (U ∪ V) →L[ℝ] E}
    (hp : ∀ f g, S (h.pair f g) = T (h.pair f g)) : S = T := by
  apply ContinuousLinearMap.ext
  exact h.induction (P := fun x => S x = T x) (isClosed_eq S.continuous T.continuous)
    hp (by rw [map_zero, map_zero])
    (fun _ _ hx hy => by rw [map_add, map_add, hx, hy])
    (fun _ _ hx => by rw [map_smul, map_smul, hx])

end Comparison

#check @Comparison.le_of_pair
#print axioms Comparison.le_of_pair
#check @Comparison.induction
#print axioms Comparison.induction
#check @Comparison.ext
#print axioms Comparison.ext

end StressTensor.IsingIII.EvenPair.Tensor
end
