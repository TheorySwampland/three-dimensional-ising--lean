module

public import UniqueCFT.Lattice.Strip.Window.GermReadBounded
public import UniqueCFT.Lattice.Strip.Window.GermReadMeasure
public import UniqueCFT.Lattice.Strip.Window.OddsGerm

/-! Approximation of a pair of independently observed bounded
multipliers by exterior spin generators. The two records may differ
and their inclusion in the sampled volume need only hold eventually. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Entropy Entropy.Kosaki Filter MeasureTheory QFTModel.Ising3D Likelihood
open UniqueCFT.Transfer (germSpace)
open scoped Topology

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {P₀ : ℕ → Pair} {U V : Set ℂ} {S T : ℕ → Finset PlaneSite}
    {f g : TemperedField → ℝ}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    (b : ∀ n, Buffer (P₀ n)) (hV : Exhausts a (fun n => (b n).volume))

private theorem measure_pair {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {F G : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (ht : TendstoInMeasure ρ F atTop f₀) (hu : TendstoInMeasure ρ G atTop g₀) :
    TendstoInMeasure (ρ.prod ρ) (fun n z => F n z.1 * G n z.2) atTop
      (fun z => f₀ z.1 * g₀ z.2) := by
  have h₁ : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (ρ.prod ρ) ρ := measurePreserving_snd
  exact binary_in_measure (· * ·) (pullback_measure h₁ hF ht) (pullback_measure h₂ hG hu)
    (fun n => (((hF n).comp measurable_fst).mul ((hG n).comp measurable_snd)).aestronglyMeasurable)
    (.of_forall fun _ _ _ hx hy' => hx.mul hy')

private theorem paired_bounded {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (B n)]
    [∀ n, MeasurableSingletonClass (A n)] [∀ n, MeasurableSingletonClass (B n)]
    {z : ∀ n, Ω → A n} {w : ∀ n, Ω → B n} {f₀ g₀ : Ω → ℝ}
    (hz : ∀ n, Measurable (z n)) (hw : ∀ n, Measurable (w n))
    (ha : ∃ F : ∀ n, A n → ℝ, (∀ n x, |F n x| ≤ 1) ∧
      TendstoInMeasure ρ (fun n x => F n (z n x)) atTop f₀)
    (hb : ∃ G : ∀ n, B n → ℝ, (∀ n x, |G n x| ≤ 1) ∧
      TendstoInMeasure ρ (fun n x => G n (w n x)) atTop g₀) :
    ∃ m : ∀ n, (A n × B n) → ℝ, (∀ n x, |m n x| ≤ 1) ∧
      TendstoInMeasure (ρ.prod ρ) (fun n x => m n (z n x.1, w n x.2))
        atTop (fun x => f₀ x.1 * g₀ x.2) := by
  obtain ⟨F, hF, ht⟩ := ha
  obtain ⟨G, hG, hu⟩ := hb
  refine ⟨fun n x => F n x.1 * G n x.2, fun n x => ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (hF n _) (hG n _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · exact measure_pair
      (F := fun n x => F n (z n x)) (G := fun n x => G n (w n x))
      (fun n => (measurable_of_finite (F n)).comp (hz n))
      (fun n => (measurable_of_finite (G n)).comp (hw n)) ht hu

theorem off_limit
    (hu : Limit r.measure (Coupling.limit_law μ) (germSpace μ U) S)
    (hv : Limit r.measure (Coupling.limit_law μ) (germSpace μ V) T)
    (hs : ∀ᶠ n in atTop, S n ⊆ (b n).volume \ (P₀ n).first)
    (ht : ∀ᶠ n in atTop, T n ⊆ (b n).volume \ (P₀ n).second)
    (hf : Measurable[Coupling.localGerm U] f) (hg : Measurable[Coupling.localGerm V] g)
    (hfb : ∀ᵐ x ∂μ.toMeasure, |f x| ≤ 1) (hgb : ∀ᵐ x ∂μ.toMeasure, |g x| ≤ 1)
    : ∃ m : ∀ n, (b n).Off → ℝ, (∀ n w, |m n w| ≤ 1) ∧
      TendstoInMeasure ((Coupling.law μ).prod (Coupling.law μ))
        (fun n z => m n (read r.spin (fun k => (b k).volume \ (P₀ k).first) n z.1,
          read r.spin (fun k => (b k).volume \ (P₀ k).second) n z.2))
        atTop (fun z => f z.1.1 * g z.2.1) := by
  exact paired_bounded
    (ρ := Coupling.law μ) (f₀ := f ∘ Prod.fst) (g₀ := g ∘ Prod.fst)
    (z := read r.spin (fun k => (b k).volume \ (P₀ k).first))
    (w := read r.spin (fun k => (b k).volume \ (P₀ k).second))
    (measurable_read r.measure _) (measurable_read r.measure _)
    (bounded_field_read r hu hs hf hfb) (bounded_field_read r hv ht hg hgb)

theorem actual_multiply_of
    (hu : Limit r.measure (Coupling.limit_law μ) (germSpace μ U) S)
    (hv : Limit r.measure (Coupling.limit_law μ) (germSpace μ V) T)
    (hs : ∀ᶠ n in atTop, S n ⊆ (b n).volume \ (P₀ n).first)
    (ht : ∀ᶠ n in atTop, T n ⊆ (b n).volume \ (P₀ n).second)
    (hf : Measurable[Coupling.localGerm U] f) (hg : Measurable[Coupling.localGerm V] g)
    (hfb : ∀ᵐ x ∂μ.toMeasure, |f x| ≤ 1) (hgb : ∀ᵐ x ∂μ.toMeasure, |g x| ≤ 1)
    {y : Plane μ →L[ℝ] Plane μ}
    (hy : ∀ x, (actual r b hV).embed (y x) =ᵐ[(Coupling.law μ).prod (Coupling.law μ)]
      fun z => (f z.1.1 * g z.2.1) * (actual r b hV).embed x z) :
    ∃ Y, (actual r b hV).Approximates Y y := by
  obtain ⟨m, hm, hm'⟩ := off_limit r b hu hv hs ht hf hg hfb hgb
  let L := actual r b hV
  have he (n : ℕ) (z : Coupling.Space × Coupling.Space) :
      (L.buffer n).observeOff (observations L.copies n z) =
        (read r.spin (fun k => (b k).volume \ (P₀ k).first) n z.1,
          read r.spin (fun k => (b k).volume \ (P₀ k).second) n z.2) := rfl
  refine ⟨_, L.approximates_multiply_measure m hm (g := fun z => f z.1.1 * g z.2.1) ?_ hy⟩
  exact hm'.congr_left fun n => .of_forall fun z => congrArg (m n) (he n z).symm

theorem actual_multiply_patch (u v : Planar.Patch)
    (hs : ∀ᶠ n in atTop, u.windowSites r.limit.1 n ⊆ (b n).volume \ (P₀ n).first)
    (ht : ∀ᶠ n in atTop, v.windowSites r.limit.1 n ⊆ (b n).volume \ (P₀ n).second)
    (hf : Measurable[Coupling.localGerm u.window] f) (hg : Measurable[Coupling.localGerm v.window] g)
    (hfb : ∀ᵐ x ∂μ.toMeasure, |f x| ≤ 1) (hgb : ∀ᵐ x ∂μ.toMeasure, |g x| ≤ 1)
    {y : Plane μ →L[ℝ] Plane μ}
    (hy : ∀ x, (actual r b hV).embed (y x) =ᵐ[(Coupling.law μ).prod (Coupling.law μ)]
      fun z => (f z.1.1 * g z.2.1) * (actual r b hV).embed x z) :
    ∃ Y, (actual r b hV).Approximates Y y :=
  actual_multiply_of r b hV (limit_of_spin r (u.window_germ r))
    (limit_of_spin r (v.window_germ r)) hs ht hf hg hfb hgb hy

end UniqueCFT.StripWindow.Germ
end
