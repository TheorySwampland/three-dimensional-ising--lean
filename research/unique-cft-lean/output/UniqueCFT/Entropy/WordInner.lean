module

public import UniqueCFT.Entropy.WordMutual

/-!
# Recovery from inner operator tests

With the left algebra fixed, approximating each right operator and its
adjoint on the vacuum suffices. Neither nestedness of the approximating
algebras nor convergence on the full Hilbert space is required here.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology MeasureTheory Kosaki Set
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {Ω : H} {X : ℕ → VonNeumannAlgebra H} {t : ℝ}

/-- Inner approximation on the vacuum and on the adjoint vacuum vector. -/
structure Inner (Ω : H) (X : ℕ → VonNeumannAlgebra H) (B : VonNeumannAlgebra H) : Prop where
  subset : ∀ n, X n ≤ B
  approx : ∀ b ∈ B, ∃ y : ℕ → H →L[ℂ] H, (∀ n, y n ∈ X n) ∧
    Tendsto (fun n => y n Ω) atTop (𝓝 (b Ω)) ∧
    Tendsto (fun n => (star (y n)) Ω) atTop (𝓝 ((star b) Ω))

omit [CompleteSpace H] in
private theorem tendsto_tmul (x : H) {y : ℕ → H} {z : H}
    (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => x ⊗ₜ[ℂ] y n) atTop (𝓝 (x ⊗ₜ[ℂ] z)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hy ⊢
  simpa only [dist_eq_norm, ← TensorProduct.tmul_sub, TensorProduct.norm_tmul, mul_zero] using
    hy.const_mul ‖x‖

theorem Inner.trial (h : Inner Ω X B) (u : Trial A B) :
    ∃ v : ∀ n, Trial A (X n),
      Tendsto (fun n => (v n).joint Ω) atTop (𝓝 (u.joint Ω)) ∧
      Tendsto (fun n => (v n).reference Ω) atTop (𝓝 (u.reference Ω)) := by
  choose y hy hj hr using fun i => h.approx _ (u.mem_right i)
  refine ⟨fun n => ⟨u.n, u.left, fun i => y i n, u.mem_left, fun i => hy i n⟩, ?_, ?_⟩
  · exact tendsto_finsetSum (f := fun i n => u.left i (y i n Ω))
      (a := fun i => u.left i (u.right i Ω)) Finset.univ
      (fun i _ => (u.left i).continuous.continuousAt.tendsto.comp (hj i))
  · exact tendsto_finsetSum
      (f := fun i n => (star (u.left i)) Ω ⊗ₜ[ℂ] (star (y i n)) Ω)
      (a := fun i => (star (u.left i)) Ω ⊗ₜ[ℂ] (star (u.right i)) Ω)
      Finset.univ (fun i _ => tendsto_tmul _ (hr i))

theorem Inner.objective (h : Inner Ω X B) (u : Trial A B) (t : ℝ) :
    ∃ v : ∀ n, Trial A (X n),
      Tendsto (fun n => (v n).objective Ω t) atTop (𝓝 (u.objective Ω t)) := by
  obtain ⟨v, hj, hr⟩ := h.trial u
  have he : Tendsto (fun n => (inner ℂ Ω ((v n).joint Ω)).re) atTop
      (𝓝 (inner ℂ Ω (u.joint Ω)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner hj)
  exact ⟨v, (he.const_mul 2).sub (((hj.norm.pow 2).const_mul t).add (hr.norm.pow 2))⟩

theorem Inner.resolvent_tendsto (h : Inner Ω X B) (hΩ : ‖Ω‖ = 1) (A : VonNeumannAlgebra H)
    (ht : 0 < t) :
    Tendsto (fun n => resolvent Ω A (X n) t) atTop (𝓝 (resolvent Ω A B t)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup ha
    obtain ⟨v, hv⟩ := h.objective u t
    filter_upwards [hv.eventually_const_lt hu] with n hn
    exact hn.trans_le ((v n).le_resolvent hΩ ht)
  · intro b hb
    exact Eventually.of_forall (fun n => (resolvent_mono hΩ le_rfl (h.subset n) ht).trans_lt hb)

/-- Recovery against a fixed finite test. The envelope is the measured
integrand on the limiting pair. -/
theorem Inner.mutual_tendsto (h : Inner Ω X B) (hΩ : ‖Ω‖ = 1) (ha : Factor A)
    (hab : Apart A B) :
    Tendsto (fun n => mutualInfo Ω A (X n)) atTop (𝓝 (mutualInfo Ω A B)) := by
  apply tendsto_integral_of_dominated_convergence
    (F := fun n => integrand (resolvent Ω A (X n))) (f := integrand (resolvent Ω A B))
    (integrand (resolvent Ω A B)) _ (ha.integrable hΩ hab)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg hΩ _ _ ht)]
    exact sub_le_sub (resolvent_mono hΩ le_rfl (h.subset n) ht) le_rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (h.resolvent_tendsto hΩ A ht).sub_const _
  · exact fun n => (ha.integrable hΩ (hab.mono le_rfl (h.subset n))).aestronglyMeasurable

end UniqueCFT.Entropy.PulseWord.Algebra
end
