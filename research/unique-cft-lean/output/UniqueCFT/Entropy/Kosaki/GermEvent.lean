module

public import UniqueCFT.Entropy.Kosaki.GermWitness
public import UniqueCFT.Entropy.Kosaki.GermInvisible
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! A countable family of binary events suffices for local observations.
Its linear span is dense in the L² subspace of the chosen sigma-algebra.
Every fixed prefix has an eventually exact finite-record implementation
on one common subsequence of the coupling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter TopologicalSpace MeasureTheory Submodule
open scoped Topology ENNReal Classical

variable {Ξ : Type*} {m : MeasurableSpace Ξ} [m₀ : MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsFiniteMeasure ν]

private theorem indicator_scale {s : Set Ξ} (hs : MeasurableSet s) (c : ℝ) :
    indicatorConstLp 2 hs (measure_ne_top ν s) c =
      c • indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [@indicatorConstLp_coeFn _ _ _ 2 ν _ s hs (measure_ne_top ν s) c,
    @indicatorConstLp_coeFn _ _ _ 2 ν _ s hs (measure_ne_top ν s) (1 : ℝ),
    Lp.coeFn_smul c (indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℝ))] with ω hc h₁ h
  rw [h, Pi.smul_apply, hc, h₁, smul_eq_mul]
  by_cases hw : ω ∈ s <;> simp [hw]

theorem germ_event_total (hm : m ≤ m₀) [SeparableSpace (Lp ℝ 2 ν)] :
    ∃ (x : ℕ → Lp ℝ 2 ν) (s : ℕ → Set Ξ),
      (∀ i, MeasurableSet[m] (s i)) ∧ (∀ i, x i ∈ lpMeas ℝ ℝ m 2 ν) ∧
      (∀ i, x i =ᵐ[ν] (s i).indicator (fun _ => (1 : ℝ))) ∧
      lpMeas ℝ ℝ m 2 ν ≤ (Submodule.span ℝ (range x)).topologicalClosure := by
  let F (s : {s : Set Ξ // MeasurableSet[m] s}) :=
    indicatorConstLp 2 (hm s.1 s.2) (measure_ne_top ν s.1) (1 : ℝ)
  let z : {s : Set Ξ // MeasurableSet[m] s} := ⟨∅, @MeasurableSet.empty Ξ m⟩
  let : Nonempty (range F) := ⟨⟨F z, Set.mem_range_self z⟩⟩
  obtain ⟨d, hd⟩ := exists_dense_seq (range F)
  choose t ht using fun i => (d i).property
  let x (i : ℕ) := F (t i)
  let N := (Submodule.span ℝ (range x)).topologicalClosure
  have hi (s : {s : Set Ξ // MeasurableSet[m] s}) : F s ∈ N := by
    have he : range x = Subtype.val '' range d := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun i => ht i)
    have hmem : F s ∈ closure (range x) := by
      rw [he]
      exact closure_subtype.mp (hd ⟨F s, Set.mem_range_self _⟩)
    exact closure_mono (show range x ⊆ (Submodule.span ℝ (range x) : Set (Lp ℝ 2 ν)) from
      Submodule.subset_span) hmem
  refine ⟨x, fun i => (t i).1, fun i => (t i).2,
    fun i => mem_lpMeas_indicatorConstLp hm (t i).2 _,
    fun i => indicatorConstLp_coeFn, ?_⟩
  intro f hf
  refine Lp.induction_stronglyMeasurable hm (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun v => v ∈ N) ?_ ?_ ?_ f (mem_lpMeas_iff_aestronglyMeasurable.mp hf)
  · intro c s hs hν
    change indicatorConstLp 2 (hm s hs) hν.ne c ∈ N
    rw [indicator_scale (ν := ν) (hm s hs)]
    exact N.smul_mem c (hi ⟨s, hs⟩)
  · intro g h hg hh _ _ _ hu hv
    exact N.add_mem hu hv
  · exact (Submodule.isClosed_topologicalClosure _).preimage continuous_subtypeVal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → Ξ} {A : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, MeasurableSpace (A n)]
    [∀ n, MeasurableSingletonClass (A n)] {z : ∀ n, Ω → A n}

/-- Stable prefixes of a family total in the bulk germ space.
The resulting labels are functions of the finite observation alone. -/
theorem stable_record_events (hm : m ≤ m₀) [SeparableSpace (Lp ℝ 2 ν)]
    (hZ : MeasurePreserving Z μ ν) (hz : ∀ n, Measurable (z n))
    (h : GermRecovery (Lp.compMeasurePreservingₗᵢ ℝ Z hZ) (lpMeas ℝ ℝ m 2 ν)
      (fun n => recordSpace μ (hz n))) :
    ∃ (k : ℕ → ℕ) (label : ∀ n, ℕ → A n → Bool) (x : ℕ → Lp ℝ 2 ν) (s : ℕ → Set Ξ),
      StrictMono k ∧ (∀ i, MeasurableSet[m] (s i)) ∧
      (∀ i, x i =ᵐ[ν] (s i).indicator (fun _ => (1 : ℝ))) ∧
      lpMeas ℝ ℝ m 2 ν ≤ (Submodule.span ℝ (range x)).topologicalClosure ∧
      ∀ᵐ ω ∂μ, ∀ l : ℕ, ∀ᶠ n in atTop,
        (fun i : Fin l => label (k n) i (z (k n) ω)) =
          (fun i : Fin l => decide (Z ω ∈ s i)) := by
  obtain ⟨x, s, hs, hx, he, htotal⟩ := germ_event_total (ν := ν) hm
  let b (i : ℕ) (ω : Ω) := decide (Z ω ∈ s i)
  have hh (i : ℕ) : (Lp.compMeasurePreservingₗᵢ ℝ Z hZ (x i)) =ᵐ[μ]
      fun ω => if b i ω then (1 : ℝ) else 0 := by
    refine (Lp.coeFn_compMeasurePreserving (x i) hZ).trans
      ((hZ.quasiMeasurePreserving.ae_eq_comp (he i)).trans ?_)
    exact ae_of_all _ fun ω => by simp [b, Set.indicator_apply]
  obtain ⟨k, label, hk, ht⟩ := h.stable_labels z (fun n => recordSpace_read (hz n)) x hx b hh
  exact ⟨k, label, x, s, hk, hs, he, htotal, ht⟩

end UniqueCFT.Entropy.Kosaki
end
