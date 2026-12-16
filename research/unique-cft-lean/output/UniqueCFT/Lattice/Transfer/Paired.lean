module

public import UniqueCFT.Lattice.Transfer.TwoEnds
public import UniqueCFT.Entropy.Transfer.Paired
import Mathlib.Tactic.Linarith

/-!
# Stable endpoint readings with pair-preserving extraction
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Transfer Entropy.Kosaki QFTModel.Ising3D
open scoped Topology Classical

variable {Ω Ξ : Type*} [MeasurableSpace Ω] {m l : MeasurableSpace Ξ} [mΞ : MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : CriticalState} {Z : Ω → Ξ} {σ : ℕ → Ω → SpinConfiguration}
    {A B : ℕ → Finset Site}
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 ρ)]
    [(lpMeas ℝ ℝ m 2 ρ).HasOrthogonalProjection] [(lpMeas ℝ ℝ l 2 ρ).HasOrthogonalProjection]

private theorem stable_bit {u : ℝ} {b : Bool}
    (hd : dist u (if b then (1 : ℝ) else 0) < 1 / 2) : decide (1 / 2 < u) = b := by
  rw [Real.dist_eq] at hd
  obtain ⟨hl, hu⟩ := abs_lt.mp hd
  cases b
  · exact decide_eq_false (by simp at hu; linarith)
  exact decide_eq_true (by simp at hl; linarith)

theorem exists_paired_endpoint (hm : m ≤ mΞ) (hZ : MeasurePreserving Z μ ρ)
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    (h : GermLimit (Lp.compMeasurePreservingₗᵢ ℝ Z hZ) (lpMeas ℝ ℝ m 2 ρ)
      (fun n => spinSpace (hσ n) (A n))) :
    ∃ (s : ℕ → ℕ) (r : Endpoint ν (σ ∘ paired s) hZ (A ∘ paired s)), StrictMono s ∧
      ∀ i, MeasurableSet[m] (r.event i) := by
  obtain ⟨x, t, ht, hx, he, hd⟩ := germ_event_total (ν := ρ) hm
  let J := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ Z hZ
  let b (i : ℕ) (ω : Ω) := decide (Z ω ∈ t i)
  have hb (i : ℕ) : J (x i) =ᵐ[μ] fun ω => if b i ω then (1 : ℝ) else 0 := by
    refine (Lp.coeFn_compMeasurePreserving (x i) hZ).trans
      ((hZ.quasiMeasurePreserving.ae_eq_comp (he i)).trans ?_)
    exact ae_of_all _ fun ω => by simp [b, Set.indicator_apply]
  let Q n := spinSpace (hσ n) (A n)
  let z n := readPattern (A n) ∘ σ n
  let F (i n : ℕ) := (Q n).starProjection (J (x i))
  choose g hg using fun i n => recordSpace_read (measurable_record (hσ n) (A n))
    (F i n) ((Q n).starProjection_apply_mem _)
  have hu (i : ℕ) : TendstoInMeasure μ (fun n => (F i n : Ω → ℝ)) atTop (J (x i)) :=
    tendstoInMeasure_of_tendsto_Lp (h.recovery _ (hx i))
  obtain ⟨s, hs, hsub⟩ := paired_measure_subsequence hu (δ := 1/2) (by norm_num)
  let k := paired s
  let label (n i : ℕ) (a : Pattern (A n)) := decide (1/2 < g i n a)
  have hstable : ∀ᵐ ω ∂μ, ∀ l : ℕ, ∀ᶠ n in atTop,
      prefixLabel label l (k n) (z (k n) ω) = fun i : Fin l => b i ω := by
    filter_upwards [hsub, ae_all_iff.mpr hb, ae_all_iff.mpr fun i => ae_all_iff.mpr (hg i)]
      with ω hω hb' hg'
    intro l
    have hnear : ∀ᶠ n in atTop, ∀ i : Fin l, dist (F i (k n) ω) (J (x i) ω) < 1 / 2 :=
      eventually_all.mpr fun i => hω i
    filter_upwards [hnear] with n hn
    funext i
    have hi := hn i
    rw [hg' i (k n), hb' i] at hi
    exact stable_bit hi
  have hlaw (n : ℕ) (f : Pattern (A n) → ℝ) :
      (∫ ω, f (z n ω) ∂μ) = ∑ a, atom ν (A n) a * f a := by
    rw [← integral_record ν (A n) f, ← (hσ n).map_eq]
    exact (integral_map (hσ n).measurable.aemeasurable
      ((measurable_of_finite f).comp (reads_pattern _).measurable).aestronglyMeasurable).symm
  refine ⟨s, ⟨fun l n => prefixLabel label l (k n), t, hstable, ?_⟩, hs, ht⟩
  intro r d hr hd' f hf u y hu'
  exact GermLimit.invisible_prefix (z := fun n => z (k n)) (p := fun n => atom ν (A (k n)))
    (label := fun n => label (k n)) (hz := fun n => measurable_record (hσ (k n)) (A (k n)))
    (h.comp (paired_cofinal hs)) (fun n => hlaw (k n)) hd hb hstable hr hd' hf hu'

theorem paired_tests_of_germs (hm : m ≤ mΞ) (hl : l ≤ mΞ)
    (hZ : MeasurePreserving Z μ ρ)
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    (g : CubicSeparation A B)
    (hA : GermLimit (Lp.compMeasurePreservingₗᵢ ℝ Z hZ) (lpMeas ℝ ℝ m 2 ρ)
      (fun n => spinSpace (hσ n) (A n)))
    (hB : GermLimit (Lp.compMeasurePreservingₗᵢ ℝ Z hZ) (lpMeas ℝ ℝ l 2 ρ)
      (fun n => spinSpace (hσ n) (B n)))
    (ha : ∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν σ μ Z A g.wall ε))
    (hb : ∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν σ μ Z B g.wall ε)) :
    ∃ (s : ℕ → ℕ) (hs : StrictMono s), TestsVanish (g.comp (paired_cofinal hs))
      (Copies.product fun n => hσ (paired s n)) := by
  obtain ⟨i, r, hi, _⟩ := exists_paired_endpoint hm hZ hσ hA
  have ui := paired_cofinal hi
  obtain ⟨j, t, hj, _⟩ := exists_paired_endpoint (A := B ∘ paired i) hl hZ
    (fun n => hσ (paired i n)) (GermLimit.comp hB ui)
  have uj := paired_cofinal hj
  have hk := ui.comp uj
  have h : TestsVanish (g.comp hk) (Copies.product fun n => hσ ((paired i ∘ paired j) n)) :=
    Endpoint.testsVanish (r.comp uj) t (fun n => hσ (paired i (paired j n)))
      (g := g.comp hk) (fun ε hε => (ha ε hε).map (fun u => u.comp hk))
      (fun ε hε => (hb ε hε).map (fun u => u.comp hk))
  refine ⟨i ∘ j, hi.comp hj, ?_⟩
  revert h
  generalize hh : paired i ∘ paired j = k at hk ⊢
  rw [paired_comp] at hh
  subst k
  exact id

end UniqueCFT.Transfer
end
