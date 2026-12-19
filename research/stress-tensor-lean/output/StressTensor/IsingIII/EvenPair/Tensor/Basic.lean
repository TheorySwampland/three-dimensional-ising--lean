module

public import UniqueCFT.Conformal.Radial.Space
public import UniqueCFT.Entropy.Kosaki.ProductNull
public import UniqueCFT.Entropy.Kosaki.ProductSigma
public import UniqueCFT.Entropy.Planar.Total
public import UniqueCFT.Field.Coupling.LocalUnion
public import UniqueCFT.Lattice.Reserve.Separated
public import Mathlib.MeasureTheory.Function.LpSeminorm.Trim

/-! Uniform comparison for products of two spatially separated records.
The event bound passes to arbitrary measurable observations under the
joint law and under independent sampling. It stays unchanged on smaller
open regions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Tensor

open Filter Set MeasureTheory UniqueCFT UniqueCFT.Coupling UniqueCFT.Radial
open UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {μ : FieldLaw} {U V U' V' : Set (Point 2)} {C D : ℝ}

/-- A comparison constant for the two orders of local sampling:
the same field, and two independent copies of it. -/
structure Comparison (μ : FieldLaw) (U V : Set (Point 2)) (C : ℝ) : Prop where
  left_open : IsOpen U
  right_open : IsOpen V
  disjoint : Disjoint U V
  one_le : 1 ≤ C
  events : ∀ s t, MeasurableSet[localField U] s → MeasurableSet[localField V] t →
    μ.toMeasure.real s * μ.toMeasure.real t ≤ C * μ.toMeasure.real (s ∩ t) ∧
    μ.toMeasure.real (s ∩ t) ≤ C * (μ.toMeasure.real s * μ.toMeasure.real t)

theorem exists_comparison {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hu : IsOpen U) (hv : IsOpen V)
    (hb : Bornology.IsBounded U)
    (hs : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ U, ∀ y ∈ V, d ≤ dist x y) :
    ∃ C, Comparison μ U V C := by
  obtain ⟨C,hC,h⟩ := exists_separated_events hμ hb hs
  refine ⟨C,hu,hv,disjoint_left.mpr ?_,hC,h⟩
  obtain ⟨d,hd,hsep⟩ := hs
  intro x hx hy
  exact hd.not_ge (by simpa only [dist_self] using hsep x hx x hy)

namespace Comparison

variable (h : Comparison μ U V C)
include h

theorem restrict (hu : IsOpen U') (hv : IsOpen V') (hi : U' ⊆ U) (hj : V' ⊆ V) :
    Comparison μ U' V' C :=
  ⟨hu,hv,h.disjoint.mono hi hj,h.one_le,
    fun s t hs ht => h.events s t (localField_mono hi _ hs) (localField_mono hj _ ht)⟩

theorem nonneg : 0 ≤ C := zero_le_one.trans h.one_le

theorem field_union : localField (U ∪ V) = localField U ⊔ localField V :=
  localField_union h.left_open h.right_open h.disjoint

/-- Comparison of the laws on the product of the two local records. -/
theorem measure :
    let p := prod_sigma_mono (localField_le U) (localField_le V)
    let ρ := μ.toMeasure.prod μ.toMeasure
    let τ := μ.toMeasure.map (fun ω => (ω,ω))
    ρ.trim p ≤ ENNReal.ofReal C • τ.trim p ∧ τ.trim p ≤ ENNReal.ofReal C • ρ.trim p := by
  let p := prod_sigma_mono (localField_le U) (localField_le V)
  let ρ := μ.toMeasure.prod μ.toMeasure
  let τ := μ.toMeasure.map (fun ω => (ω,ω))
  have hz : Measurable (fun ω : TemperedField => (ω,ω)) := measurable_id.prodMk measurable_id
  have hx (s t : Set TemperedField) (hs : MeasurableSet[localField U] s)
      (ht : MeasurableSet[localField V] t) :
      ρ.real (s ×ˢ t) ≤ C * τ.real (s ×ˢ t) ∧ τ.real (s ×ˢ t) ≤ C * ρ.real (s ×ˢ t) := by
    unfold ρ τ
    rw [measureReal_prod_prod, map_measureReal_apply hz
      ((localField_le U s hs).prod (localField_le V t ht))]
    exact h.events s t hs ht
  constructor
  · apply Measure.le_iff.mpr
    intro S hs
    rw [trim_measurableSet_eq p hs, smul_apply, trim_measurableSet_eq p hs]
    exact measure_le_on_rectangles (localField_le U) (localField_le V) h.nonneg
      (fun s t hs ht => (hx s t hs ht).1) hs
  · apply Measure.le_iff.mpr
    intro S hs
    rw [trim_measurableSet_eq p hs, smul_apply, trim_measurableSet_eq p hs]
    exact measure_le_on_rectangles (localField_le U) (localField_le V) h.nonneg
      (fun s t hs ht => (hx s t hs ht).2) hs

/-- The same measurable function on the two records has comparable
second moments with either choice of sampling. -/
theorem norm {F : TemperedField × TemperedField → ℝ}
    (hm : Measurable[(localField U).prod (localField V)] F)
    (hf : MemLp F 2 (μ.toMeasure.prod μ.toMeasure)) :
    MemLp (fun ω => F (ω,ω)) 2 μ.toMeasure ∧
    (eLpNorm (fun ω => F (ω,ω)) 2 μ.toMeasure).toReal ≤
      Real.sqrt C * (eLpNorm F 2 (μ.toMeasure.prod μ.toMeasure)).toReal ∧
    (eLpNorm F 2 (μ.toMeasure.prod μ.toMeasure)).toReal ≤
      Real.sqrt C * (eLpNorm (fun ω => F (ω,ω)) 2 μ.toMeasure).toReal := by
  let p := prod_sigma_mono (localField_le U) (localField_le V)
  let ρ := μ.toMeasure.prod μ.toMeasure
  let τ := μ.toMeasure.map (fun ω => (ω,ω))
  have hz : Measurable (fun ω : TemperedField => (ω,ω)) := measurable_id.prodMk measurable_id
  have hmap : eLpNorm F 2 τ = eLpNorm (fun ω => F (ω,ω)) 2 μ.toMeasure :=
    eLpNorm_map_measure (hm.mono p le_rfl).aestronglyMeasurable hz.aemeasurable
  have hρ : MemLp F 2 (ρ.trim p) := by
    rw [memLp_iff, eLpNorm_trim p hm.stronglyMeasurable]
    exact hf
  have hτ : MemLp F 2 (τ.trim p) :=
    MemLp.of_measure_le_smul ENNReal.ofReal_ne_top h.measure.2 hρ
  have bound (α β : Measure (TemperedField × TemperedField))
      (hαβ : α.trim p ≤ ENNReal.ofReal C • β.trim p)
      (hβ : MemLp F 2 (β.trim p)) :
      (eLpNorm F 2 α).toReal ≤ Real.sqrt C * (eLpNorm F 2 β).toReal := by
    have hle := eLpNorm_le_of_measure_le_smul (f := F) (p := 2) hαβ
    have hlt := ENNReal.mul_lt_top
      (show (ENNReal.ofReal C) ^ (1 / (2 : ℝ≥0∞)).toReal < ∞ from
        ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
      (memLp_iff.mp hβ)
    have he := ENNReal.toReal_mono hlt.ne hle
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal h.nonneg,
      eLpNorm_trim p hm.stronglyMeasurable, eLpNorm_trim p hm.stronglyMeasurable] at he
    simpa only [show (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 by simp [one_div],
      Real.sqrt_eq_rpow] using he
  rw [memLp_iff, ← hmap]
  exact ⟨memLp_of_memLp_trim p hτ, bound τ ρ h.measure.2 hρ, bound ρ τ h.measure.1 hτ⟩

end Comparison

#check @Comparison
#print axioms Comparison
#check @exists_comparison
#print axioms exists_comparison
#check @Comparison.restrict
#print axioms Comparison.restrict
#check @Comparison.nonneg
#print axioms Comparison.nonneg
#check @Comparison.field_union
#print axioms Comparison.field_union
#check @Comparison.measure
#print axioms Comparison.measure
#check @Comparison.norm
#print axioms Comparison.norm

end StressTensor.IsingIII.EvenPair.Tensor
end
