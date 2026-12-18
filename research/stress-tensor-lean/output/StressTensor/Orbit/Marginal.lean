module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integrability of products of pair weights on graphs of maximum degree
two. Each vertex can be integrated out using only a uniform square bound
for its incident edges. The argument allows repeated edges and loops. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open MeasureTheory Filter
open scoped ENNReal

variable {V E X : Type*} [DecidableEq V] [DecidableEq E] [MeasurableSpace X]

private theorem prod_le_sq (s : Finset E) (hs : s.card ≤ 2) (w : E → ℝ) :
    (∏ e ∈ s, w e) ≤ 1 + ∑ e ∈ s, (w e)^2 := by
  rcases Nat.lt_or_eq_of_le hs with h|h
  · rcases Nat.lt_or_eq_of_le (show s.card ≤ 1 by omega) with h'|h'
    · rw [Finset.card_eq_zero.mp (show s.card = 0 by omega)]
      simp
    · obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp h'
      rw [Finset.prod_singleton, Finset.sum_singleton]
      nlinarith [sq_nonneg (w e - 1)]
  obtain ⟨e,f,hne,rfl⟩ := Finset.card_eq_two.mp h
  simp only [Finset.prod_insert (Finset.notMem_singleton.mpr hne),
    Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.prod_singleton,
    Finset.sum_singleton]
  nlinarith [sq_nonneg (w e - w f)]

variable {ρ : Measure X} [IsFiniteMeasure ρ] {C : ℝ}

private theorem row_prod_le (s : Finset E) (hs : s.card ≤ 2) (w : E → X → ℝ)
    (hp : ∀ e t, 0 ≤ w e t) (hm : ∀ e, Measurable (w e))
    (hi : ∀ e ∈ s, Integrable (fun t => (w e t)^2) ρ)
    (hb : ∀ e ∈ s, (∫ t, (w e t)^2 ∂ρ) ≤ C) :
    (∫⁻ t, ENNReal.ofReal (∏ e ∈ s, w e t) ∂ρ) ≤
      ENNReal.ofReal ((∫ _ : X, (1 : ℝ) ∂ρ) + ∑ _ ∈ s, C) := by
  let F (t : X) := ∏ e ∈ s, w e t
  have hF : Measurable F := Finset.measurable_prod _ fun e _ => hm e
  have hpos (t : X) : 0 ≤ F t := Finset.prod_nonneg fun e _ => hp e t
  have hle (t : X) : F t ≤ 1 + ∑ e ∈ s, w e t ^ 2 := prod_le_sq _ hs _
  have his := integrable_finsetSum _ hi
  have hfi : Integrable F ρ := by
    refine ((integrable_const (1 : ℝ)).add his).mono' hF.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos t)]
    exact hle t
  have ht := integral_mono hfi ((integrable_const (1 : ℝ)).add his) hle
  simp only [Pi.add_apply, integral_add (integrable_const _) his, integral_finsetSum _ hi] at ht
  exact (ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hpos)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (ht.trans (add_le_add le_rfl (Finset.sum_le_sum hb))))

/-- A local factor depends on a nonempty finite set of coordinates.
Each of those sections is square-integrable with the same bound. -/
structure Sections (ρ : Measure X) (C : ℝ) (S : E → Finset V)
    (f : E → (V → X) → ℝ) : Prop where
  measurable : ∀ e, Measurable (f e)
  nonneg : ∀ e x, 0 ≤ f e x
  nonempty : ∀ e, (S e).Nonempty
  invariant : ∀ e i, i ∉ S e → ∀ x t, f e (Function.update x i t) = f e x
  square : ∀ e i, i ∈ S e → ∀ x,
    Integrable (fun t => (f e (Function.update x i t)) ^ 2) ρ ∧
      (∫ t, (f e (Function.update x i t)) ^ 2 ∂ρ) ≤ C

variable {S : E → Finset V} {f : E → (V → X) → ℝ}

private theorem Sections.integrate_one (h : Sections ρ C S f)
    (A : Finset E) (i : V) (hd : (A.filter fun e => i ∈ S e).card ≤ 2) (x : V → X) :
    (∫⁻ t, ENNReal.ofReal (∏ e ∈ A, f e (Function.update x i t)) ∂ρ) ≤
      ENNReal.ofReal ((∫ _ : X, (1 : ℝ) ∂ρ) + ∑ _ ∈ A.filter (fun e => i ∈ S e), C) *
        ENNReal.ofReal (∏ e ∈ A.filter (fun e => i ∉ S e), f e x) := by
  let s := A.filter fun e => i ∈ S e
  let u := A.filter fun e => i ∉ S e
  have he (t : X) :
      ENNReal.ofReal (∏ e ∈ A, f e (Function.update x i t)) =
        ENNReal.ofReal (∏ e ∈ s, f e (Function.update x i t)) *
          ENNReal.ofReal (∏ e ∈ u, f e x) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (s := A) (p := fun e => i ∈ S e),
      ENNReal.ofReal_mul (Finset.prod_nonneg fun e _ => h.nonneg e _)]
    congr 2
    exact Finset.prod_congr rfl fun e he => h.invariant e i (Finset.mem_filter.mp he).2 x t
  simp_rw [he]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left (row_prod_le s hd (fun e t => f e (Function.update x i t))
    (fun e _ => h.nonneg e _) (fun e => (h.measurable e).comp (measurable_update x))
    (fun e he => (h.square e i (Finset.mem_filter.mp he).2 x).1)
    (fun e he => (h.square e i (Finset.mem_filter.mp he).2 x).2)) _

theorem Sections.bound_marginal (h : Sections ρ C S f) (B : Finset V) (A : Finset E)
    (hA : ∀ e ∈ A, S e ⊆ B) (hd : ∀ i, (A.filter fun e => i ∈ S e).card ≤ 2) (x : V → X) :
    lmarginal (fun _ : V => ρ) B (fun y => ENNReal.ofReal (∏ e ∈ A, f e y)) x ≤
      ENNReal.ofReal ((∫ _ : X, (1 : ℝ) ∂ρ) + 2 * |C|) ^ B.card := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
    have h0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
      (h.nonempty e).ne_empty (Finset.subset_empty.mp (hA e he))
    simp [h0]
  | @insert i B hi ih =>
    let u := A.filter fun e => i ∉ S e
    have hu (e) (he : e ∈ u) : S e ⊆ B :=
      (Finset.subset_insert_iff_of_notMem (Finset.mem_filter.mp he).2).mp
        (hA e (Finset.mem_filter.mp he).1)
    have hd' (j) : (u.filter fun e => j ∈ S e).card ≤ 2 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ A))).trans (hd j)
    have hf : Measurable (fun y => ENNReal.ofReal (∏ e ∈ A, f e y)) :=
      (Finset.measurable_prod _ fun e _ => h.measurable e).ennreal_ofReal
    rw [lmarginal_insert' _ hf hi]
    refine le_trans (lmarginal_mono (h.integrate_one A i (hd i)) x) ?_
    unfold lmarginal
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [Finset.card_insert_of_notMem hi, pow_succ']
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)) (ih u hu hd')
    let s := A.filter fun e => i ∈ S e
    calc
      (∑ _ ∈ s, C) ≤ ∑ _ ∈ s, |C| := Finset.sum_le_sum fun _ _ => le_abs_self _
      _ = (s.card : ℝ) * |C| := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * |C| := mul_le_mul_of_nonneg_right (by exact_mod_cast hd i) (abs_nonneg _)

theorem Sections.integrable [Fintype V] (h : Sections ρ C S f) (A : Finset E)
    (hd : ∀ i, (A.filter fun e => i ∈ S e).card ≤ 2) :
    Integrable (fun x => ∏ e ∈ A, f e x) (Measure.pi fun _ : V => ρ) := by
  refine ⟨(Finset.measurable_prod _ fun e _ => h.measurable e).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
      Finset.prod_nonneg fun e _ => h.nonneg e x)).mpr ?_⟩
  rcases isEmpty_or_nonempty (V → X) with ht | ht
  · simp
  refine lt_of_le_of_lt ?_ (ENNReal.pow_lt_top (n := Fintype.card V) (ENNReal.ofReal_lt_top (r := (∫ _ : X, (1 : ℝ) ∂ρ) + 2 * |C|)))
  simpa only [lmarginal_univ, Finset.card_univ] using h.bound_marginal Finset.univ A
    (fun _ _ => Finset.subset_univ _) hd (Classical.choice ht)

def budget (ρ : Measure X) (C : ℝ) (n : ℕ) : ℝ :=
  ((∫ _ : X, (1 : ℝ) ∂ρ) + 2 * |C|) ^ n

theorem budget_nonneg (ρ : Measure X) (C : ℝ) (n : ℕ) : 0 ≤ budget ρ C n :=
  pow_nonneg (add_nonneg (integral_nonneg fun _ => zero_le_one) (by positivity)) _

theorem Sections.bound [Fintype V] [Nonempty X]
    (h : Sections ρ C S f) (A : Finset E)
    (hd : ∀ i, (A.filter fun e => i ∈ S e).card ≤ 2) :
    (∫ x, ∏ e ∈ A, f e x ∂Measure.pi fun _ : V => ρ) ≤ budget ρ C (Fintype.card V) := by
  have hpos : 0 ≤ (∫ _ : X, (1 : ℝ) ∂ρ) + 2 * |C| :=
    add_nonneg (integral_nonneg fun _ => zero_le_one) (by positivity)
  apply (ENNReal.ofReal_le_ofReal_iff (budget_nonneg ρ C _)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (h.integrable A hd)
    (Eventually.of_forall fun x => Finset.prod_nonneg fun e _ => h.nonneg e x),
    budget, ENNReal.ofReal_pow hpos]
  simpa only [lmarginal_univ, Finset.card_univ] using h.bound_marginal Finset.univ A
    (fun _ _ => Finset.subset_univ _) hd (fun _ => Classical.choice inferInstance)

end StressTensor.Orbit
end
