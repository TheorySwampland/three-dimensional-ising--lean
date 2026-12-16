module

public import UniqueCFT.Entropy.Kosaki.GermReflection
public import UniqueCFT.Entropy.Kosaki.GermScale
public import UniqueCFT.Entropy.Kosaki.GermPrefix

/-! Finite readings of the limiting germ on the coupling.
The extracted sequence supports both almost sure stabilization of
every fixed prefix and weak vanishing against arbitrary moving tests
in the bulk. Both conclusions survive further subsequences. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter MeasureTheory Submodule TopologicalSpace
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : ℕ → Type*} [∀ n, Fintype (A n)]
    {J : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {z : ∀ n, Ω → A n}
    {p : ∀ n, A n → ℝ} {π : ∀ m n, A n → B m}

/-- No bounded test centered on the observation can detect a bulk
vector in the limit of growing observation levels and finer grids. -/
def PrefixInvisible (J : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (z : ∀ n, Ω → A n)
    (p : ∀ n, A n → ℝ) (π : ∀ m n, A n → B m) : Prop :=
  ∀ {r m : ℕ → ℕ}, Tendsto r atTop atTop → Tendsto m atTop atTop →
    ∀ {f : ∀ n, A (r n) → ℝ},
      (∀ n, Transfer.Invisible p π (r n) (m n) (f n)) →
    ∀ {u : ℕ → Lp ℝ 2 μ} {x : E}, Tendsto u atTop (𝓝 (J x)) →
      Tendsto (fun n => ∫ ω, f n (z (r n) ω) * u n ω ∂μ) atTop (𝓝 0)

theorem PrefixInvisible.comp (h : PrefixInvisible J z p π)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    PrefixInvisible J (fun n => z (k n)) (fun n => p (k n)) (fun m n => π m (k n)) := by
  intro r m hr hm f hf u x hu
  exact h (hk.comp hr) hm (f := f) hf hu

/-- Integral form for tests given by pointwise representatives. -/
theorem PrefixInvisible.integral (h : PrefixInvisible J z p π)
    {r m : ℕ → ℕ} (hr : Tendsto r atTop atTop) (hm : Tendsto m atTop atTop)
    {f : ∀ n, A (r n) → ℝ} (hf : ∀ n, Transfer.Invisible p π (r n) (m n) (f n))
    {u : ℕ → Lp ℝ 2 μ} {x : E} (hu : Tendsto u atTop (𝓝 (J x)))
    {G : ℕ → Ω → ℝ} (he : ∀ n, u n =ᵐ[μ] G n) :
    Tendsto (fun n => ∫ ω, f n (z (r n) ω) * G n ω ∂μ) atTop (𝓝 0) := by
  refine (h hr hm hf hu).congr fun n => integral_congr_ae ?_
  filter_upwards [he n] with ω hw
  rw [hw]

variable {Ξ : Type*} {m : MeasurableSpace Ξ} [m₀ : MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsFiniteMeasure ν] [SeparableSpace (Lp ℝ 2 ν)]
    [(lpMeas ℝ ℝ m 2 ν).HasOrthogonalProjection] [IsProbabilityMeasure μ]
    {Z : Ω → Ξ} [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSingletonClass (A n)]

theorem GermLimit.exists_invisible_prefix (hm : m ≤ m₀)
    (hZ : MeasurePreserving Z μ ν) (hz : ∀ n, Measurable (z n))
    (h : GermLimit (Lp.compMeasurePreservingₗᵢ ℝ Z hZ) (lpMeas ℝ ℝ m 2 ν)
      (fun n => recordSpace μ (hz n)))
    (hlaw : ∀ n (F : A n → ℝ), (∫ ω, F (z n ω) ∂μ) = ∑ a, p n a * F a) :
    ∃ (k : ℕ → ℕ) (label : ∀ n, ℕ → A n → Bool) (s : ℕ → Set Ξ),
      StrictMono k ∧ (∀ i, MeasurableSet[m] (s i)) ∧
      (∀ᵐ ω ∂μ, ∀ l : ℕ, ∀ᶠ n in atTop,
        prefixLabel label l (k n) (z (k n) ω) = (fun i : Fin l => decide (Z ω ∈ s i))) ∧
      PrefixInvisible (Lp.compMeasurePreservingₗᵢ ℝ Z hZ) (fun n => z (k n))
        (fun n => p (k n)) (fun l n => prefixLabel label l (k n)) := by
  obtain ⟨k, label, x, s, hk, hs, he, hd, ht⟩ := stable_record_events hm hZ hz h.recovery
  refine ⟨k, label, s, hk, hs, ht, ?_⟩
  let event (i : ℕ) (ω : Ω) := decide (Z ω ∈ s i)
  have hh (i : ℕ) : Lp.compMeasurePreservingₗᵢ ℝ Z hZ (x i) =ᵐ[μ]
      fun ω => if event i ω then (1 : ℝ) else 0 := by
    refine (Lp.coeFn_compMeasurePreserving (x i) hZ).trans
      ((hZ.quasiMeasurePreserving.ae_eq_comp (he i)).trans ?_)
    exact ae_of_all _ fun ω => by simp [event, Set.indicator_apply]
  intro r d hr hd' f hf u y hu
  exact GermLimit.invisible_prefix (z := fun n => z (k n)) (p := fun n => p (k n))
    (label := fun n => label (k n)) (hz := fun n => hz (k n)) (h.comp hk.tendsto_atTop)
    (fun n => hlaw (k n)) hd hh ht hr hd' hf hu

end UniqueCFT.Entropy.Kosaki
end
