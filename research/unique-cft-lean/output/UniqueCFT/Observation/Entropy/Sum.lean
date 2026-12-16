module

public import Mathlib.MeasureTheory.Function.L2Space

/-! Deterministic accumulation of root mean square errors. The index set
and observation space are arbitrary. Neither independence nor pointwise
bounds on the increments are needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A root mean square estimate with its integrability witness. -/
structure L2Bound (Γ : Measure Ω) (f : Ω → ℝ) (E : ℝ) : Prop where
  memLp : MemLp f 2 Γ
  norm_le : ‖memLp.toLp f‖ ≤ E

namespace L2Bound

variable {Γ : Measure Ω} {f g : Ω → ℝ} {E B : ℝ}

theorem integral_eq_norm_sq (hf : MemLp f 2 Γ) :
    (∫ x, f x ^ 2 ∂Γ) = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, Real.inner_apply, sq]

theorem of_integral_le (hf : MemLp f 2 Γ) (hE : 0 ≤ E) (h : (∫ x, f x ^ 2 ∂Γ) ≤ E ^ 2) :
    L2Bound Γ f E := by
  rw [integral_eq_norm_sq hf] at h
  exact ⟨hf, le_of_sq_le_sq h hE⟩

theorem integral_le (h : L2Bound Γ f E) : (∫ x, f x ^ 2 ∂Γ) ≤ E ^ 2 := by
  rw [integral_eq_norm_sq h.memLp]
  exact pow_le_pow_left₀ (norm_nonneg _) h.norm_le _

theorem nonneg (h : L2Bound Γ f E) : 0 ≤ E := (norm_nonneg _).trans h.norm_le

theorem mono (h : L2Bound Γ f E) (hE : E ≤ B) : L2Bound Γ f B :=
  ⟨h.memLp, h.norm_le.trans hE⟩

theorem congr (h : L2Bound Γ f E) (he : f =ᵐ[Γ] g) : L2Bound Γ g E := by
  have hg := (memLp_congr_ae he).mp h.memLp
  refine ⟨hg, ?_⟩
  rw [← h.memLp.toLp_congr hg he]
  exact h.norm_le

theorem comp {Ω' : Type*} [MeasurableSpace Ω'] {Γ' : Measure Ω'} {T : Ω' → Ω}
    (h : L2Bound Γ f E) (ht : MeasurePreserving T Γ' Γ) :
    L2Bound Γ' (f ∘ T) E := by
  refine ⟨h.memLp.comp_measurePreserving ht, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_comp_measurePreserving h.memLp.aestronglyMeasurable ht,
    ← Lp.norm_toLp _ h.memLp]
  exact h.norm_le

theorem zero (Γ : Measure Ω) : L2Bound Γ (fun _ => 0) 0 := by
  refine ⟨MemLp.zero, ?_⟩
  change ‖(0 : Lp ℝ 2 Γ)‖ ≤ 0
  exact norm_zero.le

theorem add (h : L2Bound Γ f E) (h' : L2Bound Γ g B) :
    L2Bound Γ (fun x => f x + g x) (E + B) :=
  ⟨h.memLp.add h'.memLp, (norm_add_le _ _).trans (add_le_add h.norm_le h'.norm_le)⟩

theorem sub (h : L2Bound Γ f E) (h' : L2Bound Γ g B) :
    L2Bound Γ (fun x => f x - g x) (E + B) :=
  ⟨h.memLp.sub h'.memLp, (norm_sub_le _ _).trans (add_le_add h.norm_le h'.norm_le)⟩

/-- Triangular accumulation over an arbitrary finite family. -/
theorem sum {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} {e : ι → ℝ}
    (h : ∀ i ∈ s, L2Bound Γ (X i) (e i)) :
    L2Bound Γ (fun x => ∑ i ∈ s, X i x) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero Γ
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- A path of successive modifications, with a separate allowance for
each step. The endpoint functions themselves need not be in L². -/
theorem chain (X : ℕ → Ω → ℝ) (e : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, L2Bound Γ (fun x => X (i + 1) x - X i x) (e i)) :
    L2Bound Γ (fun x => X n x - X 0 x) (∑ i ∈ Finset.range n, e i) := by
  have hh := sum (Γ := Γ) (X := fun i x => X (i + 1) x - X i x) (e := e)
    (Finset.range n) (fun i hi => h i (Finset.mem_range.mp hi))
  exact hh.congr (Filter.Eventually.of_forall fun x => Finset.sum_range_sub (fun i => X i x) n)

end L2Bound
end UniqueCFT.Observation
end
