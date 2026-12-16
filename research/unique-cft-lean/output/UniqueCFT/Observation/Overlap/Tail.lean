module

public import UniqueCFT.Observation.Overlap.Thin
public import UniqueCFT.Observation.Collision.Window

/-! The squared norm on configurations with at least one point in a
boundary layer. A single pair majorant and one common ordinary window
suffice. The smallness threshold does not depend on the spin system. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open Filter MeasureTheory Observation Observation.Collision
open scoped Classical ENNReal Topology

/-- Union bound for integrals over a finite family of measurable sets. -/
theorem integral_union_le_sum {Y ι : Type*} [MeasurableSpace Y] [Fintype ι]
    {τ : Measure Y} {f : Y → ℝ} (hf : Integrable f τ) (hn : ∀ y, 0 ≤ f y)
    (U : ι → Set Y) (hm : ∀ i, MeasurableSet (U i)) :
    (∫ y in ⋃ i, U i, f y ∂τ) ≤ ∑ i, ∫ y in U i, f y ∂τ := by
  have hu := MeasurableSet.iUnion hm
  have hi (i : ι) := hf.indicator (hm i)
  rw [← integral_indicator hu]
  simp_rw [fun i => (integral_indicator (μ := τ) (f := f) (hm i)).symm]
  rw [← integral_finsetSum _ fun i _ => hi i]
  apply integral_mono (hf.indicator hu) (integrable_finsetSum _ fun i _ => hi i)
  intro y
  have hpos (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ (U i).indicator f y :=
    Set.indicator_nonneg (fun _ _ => hn _) _
  by_cases hy : y ∈ ⋃ i, U i
  · rw [Set.indicator_of_mem hy]
    obtain ⟨i, hi'⟩ := Set.mem_iUnion.mp hy
    exact (Set.indicator_of_mem hi' f).symm.le.trans
      (Finset.single_le_sum hpos (Finset.mem_univ i))
  · rw [Set.indicator_of_notMem hy]
    exact Finset.sum_nonneg hpos

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {q : (Fin 2 → X) → ℝ} {S : Set X} {n : ℕ} {γ c K l : ℝ}

/-- One distinguished label and n-1 ordinary labels, with a union
bound over the choice of the exceptional position. -/
def boundaryTailCost (μ : Measure X) (q : (Fin 2 → X) → ℝ)
    (K d : ℝ) (n : ℕ) (S : Set X) : ℝ :=
  n * boundaryCost μ q 1 K (fun _ : Fin (n - 1) => d) S

theorem exists_boundary_cutoff (hq : Integrable q (Measure.pi (fun _ => μ)))
    (K d : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ S : Set X, μ S ≤ δ → boundaryTailCost μ q K d n S ≤ ε := by
  have ht : Tendsto (fun S => boundaryTailCost μ q K d n S) (comap μ (𝓝 0)) (𝓝 0) := by
    have h := tendsto_boundaryCost (S := id) hq (tendsto_comap (f := μ) (x := 𝓝 0))
      1 K (fun _ : Fin (n - 1) => d)
    simpa only [boundaryTailCost, id_eq, mul_zero] using h.const_mul (n : ℝ)
  obtain ⟨δ, hδ, hS⟩ := (ENNReal.nhds_zero_basis_Iic.comap μ).eventually_iff.mp
    (ht.eventually_le_const hε)
  exact ⟨δ, hδ, fun _ hs => hS hs⟩

variable {B Ω : Type*} [MeasurableSpace B] [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ρ : Measure B} [IsProbabilityMeasure ρ]
    {p : B → Ω → ℝ} {ξ : Ω → X → ℝ}
    (mp : ∀ σ, Measurable (fun b => p b σ))
    (hp : ∀ b σ, 0 ≤ p b σ) (hp1 : ∀ b, ∑ σ, p b σ = 1)
    (mξ : ∀ σ, Measurable (ξ σ)) (hc : 0 < c) (hK : 1 ≤ K)
    (hw : Window ρ p ξ γ c K μ l) (hq : Integrable q (Measure.pi (fun _ => μ)))
    (hpair : ∀ᵐ x ∂Measure.pi (fun _ => μ),
      (∫ b, weightedMoment (p b) (fun _ => 1) ξ x ^ 2 ∂ρ) ≤ q x)

include mp hp hp1 mξ hc hK hw hq hpair

/-- One prescribed label lies in the exceptional set. -/
theorem boundary_at_label (j : Fin (n + 1)) (S : Set X) :
    (∫ z in Set.univ ×ˢ {x : Fin (n + 1) → X | x j ∈ S},
      weightedMoment (p z.1) (fun _ => 1) ξ z.2 ^ 2 ∂ρ.prod (Measure.pi (fun _ => μ))) ≤
      boundaryCost μ q 1 K (fun _ : Fin n => dose γ c l) S := by
  let U (i : Fin (n + 1)) := if i = j then S else Set.univ
  let κ (i) := μ.restrict (U i)
  have he : {x : Fin (n + 1) → X | x j ∈ S} = Set.univ.pi U := by
    ext x
    constructor
    · intro hx i _
      by_cases hi : i = j
      · simpa only [U, hi, ↓reduceIte] using (show x j ∈ S from hx)
      · simp [U, hi]
    · intro hx
      change x j ∈ S
      simpa only [U, ↓reduceIte] using hx j (Set.mem_univ j)
  have hi (i) (s t : Ω) : Integrable (fun y => ξ s y * ξ t y) (κ i) :=
    (hw.integrable s t).integrableOn
  have h₀ : κ j = μ.restrict S := by simp [κ, U]
  have h₁ (i : Fin n) : κ (j.succAbove i) = μ := by simp [κ, U, Fin.succAbove_ne]
  have hm := integrable_weightedMoment_sq (ρ := ρ) (A := fun _ _ => 1)
    mp hp hp1 (fun _ => measurable_const) (fun _ _ => le_of_eq abs_one) mξ hi
  rw [he, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_pi_pi,
    integral_prod _ hm]
  have hh := collision_with_distinguished (ρ := ρ) (A := fun _ _ => 1)
    (c := fun _ : Fin n => dose γ c l) mp hp hp1 j (fun _ => measurable_const)
    (fun _ _ => le_of_eq abs_one) hi (fun _ => dose_pos hc hw.pos) hK
    (fun i => by rw [h₁]; exact hw.moment.pos.2)
    (fun i => by rw [h₁]; exact hw.moment.neg.2)
  apply hh.trans
  unfold boundaryCost
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  rw [overlap_second_eq mp hp hp1 mξ (hi j), h₀, ← Measure.restrict_pi_pi]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => integral_nonneg fun _ =>
    sq_nonneg _) hq.integrableOn (ae_restrict_of_ae hpair)

/-- The boundary layer in the full joint record and position measure.
For order zero the exceptional set is empty. -/
theorem boundary_tail (n : ℕ) (hS : MeasurableSet S) :
    (∫ z in Set.univ ×ˢ {x : Fin n → X | ∃ i, x i ∈ S},
      weightedMoment (p z.1) (fun _ => 1) ξ z.2 ^ 2 ∂ρ.prod (Measure.pi (fun _ => μ))) ≤
      boundaryTailCost μ q K (dose γ c l) n S := by
  cases n with
  | zero => simp [boundaryTailCost]
  | succ n =>
    let U (i : Fin (n + 1)) := (Set.univ : Set B) ×ˢ {x : Fin (n + 1) → X | x i ∈ S}
    have he : (Set.univ : Set B) ×ˢ {x : Fin (n + 1) → X | ∃ i, x i ∈ S} = ⋃ i, U i := by
      ext z
      simp [U]
    have hu (i) : MeasurableSet (U i) :=
      MeasurableSet.univ.prod ((measurable_pi_apply i) hS)
    have hi := integrable_weightedMoment_sq (ρ := ρ) (A := fun _ _ => 1)
      (κ := fun _ : Fin (n + 1) => μ) mp hp hp1 (fun _ => measurable_const)
      (fun _ _ => le_of_eq abs_one) mξ (fun _ => hw.integrable)
    rw [he]
    apply (integral_union_le_sum hi (fun _ => sq_nonneg _) U hu).trans
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      boundary_at_label mp hp hp1 mξ hc hK hw hq hpair i S)).trans_eq
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, boundaryTailCost,
      Nat.add_sub_cancel]

end UniqueCFT.Overlap
end
