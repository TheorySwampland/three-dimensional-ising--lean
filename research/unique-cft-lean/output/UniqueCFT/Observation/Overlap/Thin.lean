module

public import UniqueCFT.Observation.Overlap.Boundary

/-! Uniform absolute continuity at a single label. The cost depends on
the set only through a pair integral of the common majorant. The spin
model, report and the other windows need not be fixed in taking limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory Filter Observation.Mixture
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SigmaFinite ν]
    {q : (Fin 2 → X) → ℝ} {m : ℕ} {K a : ℝ} {c : Fin m → ℝ}

/-- Cost of allowing one distinguished label in a possibly thin set. -/
def boundaryCost (ν : Measure X) (q : (Fin 2 → X) → ℝ) (a K : ℝ)
    (c : Fin m → ℝ) (S : Set X) : ℝ :=
  a ^ 2 * (Real.sqrt (∫ x in Set.univ.pi (fun _ => S), q x ∂Measure.pi (fun _ => ν)) *
    Real.sqrt (squareCost K c))

/-- Any shrinking family of sets works. No nesting, regularity of the
boundary, or subsequence choice is required. -/
theorem tendsto_boundaryCost {ι : Type*} {l : Filter ι} {S : ι → Set X}
    (hq : Integrable q (Measure.pi (fun _ => ν))) (hS : Tendsto (fun i => ν (S i)) l (𝓝 0))
    (a K : ℝ) (c : Fin m → ℝ) :
    Tendsto (fun i => boundaryCost ν q a K c (S i)) l (𝓝 0) := by
  let U := fun i => Set.univ.pi (fun _ : Fin 2 => S i)
  have hv : Tendsto (⇑(Measure.pi (fun _ : Fin 2 => ν)) ∘ U) l (𝓝 0) := by
    have ht := ((ENNReal.continuous_pow 2).tendsto 0).comp hS
    simp only [Function.comp_def, U, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, zero_pow (by decide : 2 ≠ 0)] at ht ⊢
    exact ht
  have hi := hq.tendsto_setIntegral_nhds_zero hv
  simpa only [boundaryCost, Real.sqrt_zero, zero_mul, mul_zero, U] using
    (hi.sqrt.mul_const (Real.sqrt (squareCost K c))).const_mul (a ^ 2)

/-- The model and the report spaces can vary along the family. Only
their common deterministic bound enters this limit argument. -/
theorem tendsto_zero_of_boundaryCost {ι : Type*} {l : Filter ι} {S : ι → Set X}
    (hq : Integrable q (Measure.pi (fun _ => ν))) (hS : Tendsto (fun i => ν (S i)) l (𝓝 0))
    {I : ι → ℝ} (h : ∀ᶠ i in l, 0 ≤ I i ∧ I i ≤ boundaryCost ν q a K c (S i)) :
    Tendsto I l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_boundaryCost hq hS a K c)
    (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2)

variable {B Ω : Type*} [MeasurableSpace B] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ρ : Measure B} [IsProbabilityMeasure ρ] {κ : Fin (m + 1) → Measure X}
    [∀ i, SigmaFinite (κ i)] {ξ : Ω → X → ℝ} {p A : B → Ω → ℝ}

/-- For a finite model the first label may be restricted to any set S.
A single common envelope on the ambient region controls all choices. -/
theorem collision_le_boundaryCost (mp : ∀ s, Measurable (fun b => p b s))
    (hp : ∀ b s, 0 ≤ p b s) (hp1 : ∀ b, ∑ s, p b s = 1)
    (mA : ∀ s, Measurable (fun b => A b s)) (hA : ∀ b s, |A b s| ≤ a)
    (mξ : ∀ s, Measurable (ξ s))
    (hξ : ∀ i s t, Integrable (fun y => ξ s y * ξ t y) (κ i))
    (hc : ∀ i, 0 < c i) (hK : 1 ≤ K)
    (hpos : ∀ i, (∫ z, Real.exp (c i * windowProduct (κ i.succ) ξ z.2.1 z.2.2)
      ∂replicaLaw ρ p p) ≤ K)
    (hneg : ∀ i, (∫ z, Real.exp (-(c i * windowProduct (κ i.succ) ξ z.2.1 z.2.2))
      ∂replicaLaw ρ p p) ≤ K)
    (hq : Integrable q (Measure.pi (fun _ => ν)))
    (hpair : ∀ᵐ x ∂Measure.pi (fun _ => ν),
      (∫ b, weightedMoment (p b) (fun _ => 1) ξ x ^ 2 ∂ρ) ≤ q x)
    {S : Set X} (hS : κ 0 = ν.restrict S) :
    (∫ b, ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi κ ∂ρ) ≤
      boundaryCost ν q a K c S := by
  have he : Measure.pi (fun _ : Fin 2 => κ 0) =
      (Measure.pi (fun _ : Fin 2 => ν)).restrict (Set.univ.pi (fun _ => S)) := by
    rw [hS, Measure.restrict_pi_pi]
  unfold boundaryCost
  rw [← he]
  apply collision_of_pair_majorant mp hp hp1 mA hA mξ hξ hc hK hpos hneg
  · rw [he]
    exact hq.integrableOn
  · rw [he]
    exact ae_restrict_of_ae hpair

end UniqueCFT.Overlap
end
