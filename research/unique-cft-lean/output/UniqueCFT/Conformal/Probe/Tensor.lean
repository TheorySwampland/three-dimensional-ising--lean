module

public import UniqueCFT.Observation.MixtureConditionalMoment
public import UniqueCFT.Observation.Overlap.Joint
import Mathlib.Tactic.Ring

/-! A finite observation and its spatial realization. Products of the
spatial signals give the same moment distance as the coordinate tensor
on any common orthonormal basis. The two spin spaces may differ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Observation.Mixture Overlap
open scoped RealInnerProductSpace

variable {X Ω Ω' E I : Type*} [MeasurableSpace X] [Fintype Ω] [Fintype Ω']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
  {μ : Measure X} {S : Ω → E} {T : Ω' → E} {ξ : Ω → X → ℝ} {η : Ω' → X → ℝ}

/-- Only pairwise integrability and preservation of the Gram entries
are needed to identify the tensors. -/
structure Pairing (μ : Measure X) (S : Ω → E) (T : Ω' → E)
    (ξ : Ω → X → ℝ) (η : Ω' → X → ℝ) : Prop where
  integrable : ∀ i j, Integrable (fun y => ξ i y * η j y) μ
  inner : ∀ i j, (∫ y, ξ i y * η j y ∂μ) = ⟪S i, T j⟫

variable [SigmaFinite μ]

/-- Integrating in each of the physical positions first yields the
bilinear contraction, also at order zero. -/
theorem Pairing.integral_mul (h : Pairing μ S T ξ η)
    (p : Ω → ℝ) (q : Ω' → ℝ) (n : ℕ) :
    Integrable (fun x => weightedMoment p 1 ξ x * weightedMoment q 1 η x)
      (Measure.pi (fun _ : Fin n => μ)) ∧
    (∫ x : Fin n → X, weightedMoment p 1 ξ x * weightedMoment q 1 η x
      ∂Measure.pi (fun _ => μ)) = contraction p q S T n := by
  let f (i : Ω) (j : Ω') (x : Fin n → X) :=
    p i * q j * ∏ k, (ξ i (x k) * η j (x k))
  have hi (i : Ω) (j : Ω') : Integrable (f i j) (Measure.pi (fun _ => μ)) := by
    have hu := Integrable.fintype_prod (μ := fun _ : Fin n => μ)
      (f := fun _ y => ξ i y * η j y) (fun _ => h.integrable i j)
    exact hu.const_mul _
  have he : (fun x => weightedMoment p 1 ξ x * weightedMoment q 1 η x) =
      fun x : Fin n → X => ∑ i, ∑ j, f i j x := by
    funext x
    rw [weightedMoment, weightedMoment, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [f, Pi.one_apply, mul_one, Finset.prod_mul_distrib]
    ring
  rw [he]
  have hs (i : Ω) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  refine ⟨integrable_finsetSum _ fun i _ => hs i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hs i, contraction]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (μ := fun _ : Fin n => μ) (fun _ y => ξ i y * η j y)]
  simp only [h.inner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The spatial version of the squared tensor distance. -/
theorem integral_distance_sq (hS : Pairing μ S S ξ ξ) (hST : Pairing μ S T ξ η)
    (hT : Pairing μ T T η η) (p : Ω → ℝ) (q : Ω' → ℝ)
    (b : OrthonormalBasis I ℝ E) (n : ℕ) :
    (∫ x : Fin n → X, (weightedMoment p 1 ξ x - weightedMoment q 1 η x) ^ 2
      ∂Measure.pi (fun _ => μ)) = momentDistanceSq p q S T b n := by
  obtain ⟨ha, ha'⟩ := hS.integral_mul p p n
  obtain ⟨hb, hb'⟩ := hST.integral_mul p q n
  obtain ⟨hc, hc'⟩ := hT.integral_mul q q n
  simp_rw [sub_sq, sq, mul_assoc]
  rw [integral_add (ha.sub' (hb.const_mul 2)) hc, integral_sub ha (hb.const_mul 2),
    integral_const_mul, ha', hb', hc', momentDistanceSq_eq]

variable {B : Type*} [MeasurableSpace B] {ρ : Measure B}
  {p : B → Ω → ℝ} {q : B → Ω' → ℝ}

/-- Difference of the two kernels after conditioning on the same
exterior record. The coordinates in a kernel are spatial positions. -/
def difference (p : B → Ω → ℝ) (q : B → Ω' → ℝ)
    (ξ : Ω → X → ℝ) (η : Ω' → X → ℝ) (n : ℕ) (z : B × (Fin n → X)) : ℝ :=
  weightedMoment (p z.1) 1 ξ z.2 - weightedMoment (q z.1) 1 η z.2

theorem Pairing.memLp [IsProbabilityMeasure ρ] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (h : Pairing μ S S ξ ξ)
    (mp : ∀ i, Measurable fun y => p y i) (hp : ∀ y i, 0 ≤ p y i)
    (hp1 : ∀ y, ∑ i, p y i = 1) (mξ : ∀ i, Measurable (ξ i)) (n : ℕ) :
    MemLp (fun z : B × (Fin n → X) => weightedMoment (p z.1) 1 ξ z.2) 2
      (ρ.prod (Measure.pi (fun _ => μ))) := by
  have hm : Measurable (fun z : B × (Fin n → X) =>
      weightedMoment (p z.1) 1 ξ z.2) := by
    unfold weightedMoment
    fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  exact integrable_weightedMoment_sq (ρ := ρ) (κ := fun _ : Fin n => μ)
    (A := fun _ _ => 1) (a := 1) mp hp hp1 (fun _ => measurable_const)
    (fun _ _ => le_of_eq abs_one) mξ (fun _ => h.integrable)

theorem conditionalMomentDistanceSq_eq [SigmaFinite ρ] (hS : Pairing μ S S ξ ξ)
    (hST : Pairing μ S T ξ η) (hT : Pairing μ T T η η)
    (b : OrthonormalBasis I ℝ E) (n : ℕ)
    (hi : Integrable (fun z => difference p q ξ η n z ^ 2)
      (ρ.prod (Measure.pi (fun _ => μ)))) :
    conditionalMomentDistanceSq ρ p q S T b n =
      ∫ z, difference p q ξ η n z ^ 2 ∂ρ.prod (Measure.pi (fun _ => μ)) := by
  rw [integral_prod _ hi, conditionalMomentDistanceSq]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y =>
    (integral_distance_sq hS hST hT (p y) (q y) b n).symm

end UniqueCFT.Probe
end
