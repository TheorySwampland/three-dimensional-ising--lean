module

public import UniqueCFT.Entropy.Kosaki.GermProjection
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Turning countably many recovered germ events into finite labels.
A single subsequence works simultaneously for every fixed prefix.
The threshold is separated from both values of an indicator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter MeasureTheory
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Simultaneously stabilize all coordinates up to a fixed tolerance.
The extraction may be performed under any additional cofinal constraints
by first restricting the given sequence. -/
theorem simultaneous_measure_subsequence {f : ℕ → ℕ → Ω → ℝ} {g : ℕ → Ω → ℝ}
    (h : ∀ i, TendstoInMeasure μ (f i) atTop (g i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂μ, ∀ i : ℕ,
      ∀ᶠ n in atTop, dist (f i (k n) ω) (g i ω) < δ := by
  let bad (i n : ℕ) := {ω | δ ≤ dist (f i n ω) (g i ω)}
  have ht (i : ℕ) : Tendsto (fun n => μ (bad i n)) atTop (𝓝 0) :=
    tendstoInMeasure_iff_dist.mp (h i) δ hδ
  have he (j : ℕ) : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (j + 1),
      μ (bad i n) ≤ (2 : ℝ≥0∞)⁻¹ ^ j := by
    rw [eventually_all_finset]
    exact fun i _ => (ht i).eventually_le_const
      (pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)))
  obtain ⟨k, hk, hκ⟩ := extraction_forall_of_eventually he
  refine ⟨k, hk, ae_all_iff.mpr fun i => ?_⟩
  let A (n : ℕ) := if i ≤ n then bad i (k n) else ∅
  have ha (n : ℕ) : μ (A n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    unfold A
    split
    · exact hκ n i (Finset.mem_range.mpr (by omega))
    · simp
  have hs : (∑' n, μ (A n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum ha)
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω, eventually_ge_atTop i] with n hn hi
  simpa [A, hi, bad] using hn

private theorem threshold_half {u : ℝ} {b : Bool}
    (hd : dist u (if b then (1 : ℝ) else 0) < 1 / 2) : decide (1 / 2 < u) = b := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Real.dist_eq, sub_zero] at hd
    exact decide_eq_false (not_lt.mpr (le_abs_self u |>.trans hd.le))
  · simp only [↓reduceIte, Real.dist_eq] at hd
    exact decide_eq_true (by linarith [(abs_lt.mp hd).1])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {P : Submodule ℝ E}
    {Q : ℕ → Submodule ℝ (Lp ℝ 2 μ)} [∀ n, (Q n).HasOrthogonalProjection]

/-- A finite record reads approximating binary labels for any countable
list of germ events. The model supplies the realization of its record
subspace as functions of the finite labels. -/
theorem GermRecovery.stable_labels (h : GermRecovery J P Q)
    {A : ℕ → Type*} (z : ∀ n, Ω → A n)
    (hread : ∀ n, ∀ f ∈ Q n, ∃ g : A n → ℝ, f =ᵐ[μ] (fun ω => g (z n ω)))
    (x : ℕ → E) (hx : ∀ i, x i ∈ P) (b : ℕ → Ω → Bool)
    (hb : ∀ i, J (x i) =ᵐ[μ] fun ω => if b i ω then (1 : ℝ) else 0) :
    ∃ (k : ℕ → ℕ) (label : ∀ n, ℕ → A n → Bool), StrictMono k ∧
      ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ n in atTop,
        (fun i : Fin m => label (k n) i (z (k n) ω)) = fun i : Fin m => b i ω := by
  let f (i n : ℕ) := (Q n).starProjection (J (x i))
  choose g hg using fun i n => hread n (f i n) ((Q n).starProjection_apply_mem _)
  have ht (i : ℕ) : TendstoInMeasure μ (fun n => (f i n : Ω → ℝ)) atTop (J (x i)) :=
    tendstoInMeasure_of_tendsto_Lp (h _ (hx i))
  obtain ⟨k, hk, hsub⟩ := simultaneous_measure_subsequence ht (δ := 1 / 2) (by norm_num)
  refine ⟨k, fun n i a => decide (1 / 2 < g i n a), hk, ?_⟩
  have hall := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hg i))
  filter_upwards [hall, ae_all_iff.mpr hb, hsub] with ω hω hbω hs
  intro m
  have he : ∀ᶠ n in atTop, ∀ i : Fin m, dist (f i (k n) ω) (J (x i) ω) < 1 / 2 :=
    eventually_all.mpr fun i => hs i
  filter_upwards [he] with n hn
  funext i
  have hd := hn i
  rw [hω i (k n), hbω i] at hd
  exact threshold_half hd

end UniqueCFT.Entropy.Kosaki
end
