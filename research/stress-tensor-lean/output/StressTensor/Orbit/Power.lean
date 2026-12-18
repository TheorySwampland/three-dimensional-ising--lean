module

public import StressTensor.Orbit.Repeat

/-! Uniform integral budgets for all powers of a single reading, allowing
a common pair of small shifts which can depend on the lattice spacing. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

theorem Tail.bound {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {F : ℕ → X → ℝ} (h : Tail ρ F) : ∃ M : ℝ, ∀ᶠ n in atTop, (∫ x, F n x ∂ρ) ≤ M := by
  obtain ⟨D,_,hd⟩ := h 1 one_pos
  refine ⟨(∫ _ : X, D ∂ρ) + 1,?_⟩
  filter_upwards [hd] with n hn
  obtain ⟨q,hq,_,hi,he⟩ := hn
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const D).add hq) he).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const D) hq]
  exact add_le_add le_rfl hi

theorem uniform_of_sequence {X : Type*} (F : ℕ → X → ℝ) (s : X → Prop)
    (h : ∀ (n : ℕ → ℕ), Tendsto n atTop atTop → ∀ u : ℕ → X, (∀ i, s (u i)) →
      ∃ M : ℝ, ∀ᶠ i in atTop, F (n i) (u i) ≤ M) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ u, s u → F n u ≤ M := by
  by_contra hn
  have hx (i : ℕ) : ∃ (n : ℕ) (u : X), i ≤ n ∧ s u ∧ (i : ℝ) < F n u := by
    by_contra! h'
    exact hn ⟨i,(eventually_ge_atTop i).mono fun n hi u hu => h' n u hi hu⟩
  choose n u hu using hx
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono (fun i => (hu i).1) tendsto_id
  obtain ⟨M,hM⟩ := h n ht u (fun i => (hu i).2.1)
  obtain ⟨i,hi,hj⟩ := (hM.and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M))).exists
  exact ((hu i).2.2.not_ge (hi.trans hj))

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R B δ : ℝ} {f : Point 2 → ℝ} {g h : Fin 4}

theorem placed_power_bound
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (hR : 0 < R)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ)
    (hg : PairGap g h f δ) (k : ℕ) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ u : Shift, ‖u‖ ≤ min 1 (δ/4) →
      (∫ σ, placed ν p (P n) g h R f u σ ^ k ∂ν.val.toMeasure) ≤ M := by
  refine uniform_of_sequence (fun n u =>
    ∫ σ, placed ν p (P n) g h R f u σ ^ k ∂ν.val.toMeasure)
      (fun u => ‖u‖ ≤ min 1 (δ/4)) ?_
  intro n hn u hu
  have ha : IsSubsequentialScalingLimit ν p (mesh ∘ n) μ :=
    ⟨⟨fun _ => hμ.1.1 _,hμ.1.2.comp hn⟩,hμ.2.comp hn⟩
  have ht := Plan.moment_tail (fun j => copies k g h (u j))
    (mesh := mesh ∘ n) (L := R) (fun j => copiesGrid (P (n j)) k g h) ha hK
    (half_pos hδ) (show 0 < 2 * (R+1) by positivity)
    (copiesWeight_bound k hb) (Eventually.of_forall fun j => copies_good k R hδ hg (hu j))
  obtain ⟨M,hM⟩ := ht.bound
  refine ⟨M,?_⟩
  filter_upwards [hM] with i hi
  exact (integral_placed_power ν p (P (n i)) k g h R hf hb (u i)).trans_le hi

end StressTensor.Orbit
end
