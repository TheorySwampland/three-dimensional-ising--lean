module

public import UniqueCFT.Entropy.Planar.Projection
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique

/-! Indicators of intersections of events in two records are total
in the L² space of the joint record, under the original joint law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Set MeasurableSpace

variable {α : Type*} {m v n : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]

variable (v n) in
def intersections : Set (Set α) :=
  {u | ∃ s t, MeasurableSet[v] s ∧ MeasurableSet[n] t ∧ s ∩ t = u}

omit m₀ in
theorem generate_intersections :
    generateFrom (intersections v n) = v ⊔ n := by
  refine le_antisymm (generateFrom_le ?_) (sup_le ?_ ?_)
  · rintro _ ⟨s, t, hs, ht, rfl⟩
    exact ((show v ≤ v ⊔ n from le_sup_left) _ hs).inter ((show n ≤ v ⊔ n from le_sup_right) _ ht)
  · intro s hs
    exact measurableSet_generateFrom ⟨s, univ, hs, MeasurableSet.univ, inter_univ s⟩
  · intro t ht
    exact measurableSet_generateFrom ⟨univ, t, MeasurableSet.univ, ht, univ_inter t⟩

omit m₀ in
theorem pi_intersections : IsPiSystem (intersections v n) := by
  rintro _ ⟨s, t, hs, ht, rfl⟩ _ ⟨u, w, hu, hw, rfl⟩ _
  exact ⟨s ∩ u, t ∩ w, hs.inter hu, ht.inter hw, inter_inter_inter_comm _ _ _ _⟩

omit [IsFiniteMeasure μ] in
theorem integral_zero_of_intersections {f : α → ℂ} (hf : Integrable f μ)
    (hv : v ≤ m₀) (hn : n ≤ m₀)
    (h : ∀ s t, MeasurableSet[v] s → MeasurableSet[n] t → ∫ ω in s ∩ t, f ω ∂μ = 0) :
    ∀ s : Set α, MeasurableSet[v ⊔ n] s → ∫ ω in s, f ω ∂μ = 0 := by
  have hm := sup_le hv hn
  have hzero : ∫ ω, f ω ∂μ = 0 := by
    simpa using h univ univ MeasurableSet.univ MeasurableSet.univ
  intro s hs
  induction s, hs using MeasurableSpace.induction_on_inter
      (generate_intersections (v := v) (n := n)).symm pi_intersections with
  | empty => simp
  | basic s hs =>
    obtain ⟨u, w, hu, hw, rfl⟩ := hs
    exact h u w hu hw
  | compl s hs ih =>
    have ht := integral_add_compl (hm _ hs) hf
    rwa [ih, zero_add, hzero] at ht
  | iUnion s hd hs ih =>
    rw [integral_iUnion (fun i => hm _ (hs i)) hd hf.integrableOn]
    simp [ih]

theorem zero_of_intersections {f : Lp ℂ 2 μ}
    (hv : v ≤ m₀) (hn : n ≤ m₀) (hf : f ∈ lpMeas ℂ ℂ (v ⊔ n) 2 μ)
    (h : ∀ s t, MeasurableSet[v] s → MeasurableSet[n] t → ∫ ω in s ∩ t, f ω ∂μ = 0) :
    f = 0 := by
  have hi := (Lp.memLp f).integrable (by norm_num)
  have hz := integral_zero_of_intersections hi hv hn h
  apply Lp.ext
  exact (Lp.ae_eq_zero_of_forall_setIntegral_eq_zero' ℂ (sup_le hv hn) f
    (by norm_num) (by norm_num) (fun _ _ _ => hi.integrableOn)
    (fun _ hs _ => hz _ hs) (mem_lpMeas_iff_aestronglyMeasurable.mp hf)).trans
      (Lp.coeFn_zero ℂ 2 μ).symm

private theorem clm_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (ht : star T = 0) : T = 0 := star_eq_zero.mp ht

theorem operator_zero_of_intersections [Fact (m ≤ m₀)]
    (hv : v ≤ m) (hn : n ≤ m) (hj : lpMeas ℂ ℂ m 2 μ ≤ lpMeas ℂ ℂ (v ⊔ n) 2 μ)
    {T : Space m μ →L[ℂ] Space m μ}
    (h : ∀ s t, MeasurableSet[v] s → MeasurableSet[n] t → ∃ y : Space m μ,
      y.val =ᵐ[μ] (s ∩ t).indicator (fun _ => (1 : ℂ)) ∧ T y = 0) :
    T = 0 := by
  have h₀ := (Fact.out : m ≤ m₀)
  have hstar : star T = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change (star T x).val = 0
    refine zero_of_intersections (hv.trans h₀) (hn.trans h₀) (hj (star T x).property) ?_
    intro s t hs ht
    obtain ⟨y, hy, hTy⟩ := h s t hs ht
    have hst : MeasurableSet (s ∩ t) := (hv.trans h₀ _ hs).inter (hn.trans h₀ _ ht)
    have he : y.val = indicatorConstLp 2 hst (measure_ne_top μ _) (1 : ℂ) :=
      Lp.ext (hy.trans indicatorConstLp_coeFn.symm)
    rw [← L2.inner_indicatorConstLp_one hst (measure_ne_top μ _), ← he]
    change inner ℂ y (star T x) = 0
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      hTy, inner_zero_left]
  exact clm_zero hstar

end UniqueCFT.Entropy.Planar
end
