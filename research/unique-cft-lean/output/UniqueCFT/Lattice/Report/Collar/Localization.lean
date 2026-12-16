module

public import UniqueCFT.Lattice.Report.Collar.Cauchy
public import UniqueCFT.Entropy.Kosaki.GermWitness
public import UniqueCFT.Entropy.Kosaki.GermPrefix
import Mathlib.Tactic.Linarith

/-! Frozen local functions of the limiting signals approximate the moving
feature vectors. The closure of the measurable subspace then contains the
microscopic density limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open ProbabilityTheory UniqueCFT.Transfer
open Entropy.Transfer (Averaging)
open Observation

open Entropy.Transfer (Draw density integral_test row_pair col_pair)
open Filter
open scoped RealInnerProductSpace Topology

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : CriticalState} {Z : Copies μ ν} {S T : ℕ → Finset Site}
    {E F : Type*} {s : ℕ → SpinConfiguration → E} {t : ℕ → SpinConfiguration → F}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

open Entropy.Kosaki

variable {x : Ω → E} {y : Ω → F}

lemma Regular.continuous {g : E → F → ℝ} (hg : Regular g) :
    Continuous (fun z : E × F => g z.1 z.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro u z hu
  have ht := (shiftDistance_tendsto ((continuous_fst.tendsto z).comp hu)).add
    (shiftDistance_tendsto ((continuous_snd.tendsto z).comp hu))
  rw [zero_add] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Function.comp_apply, Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun _ => hg.shift _ _ _ _) ht

omit [BorelSpace E] [BorelSpace F] in
lemma regular_zero : Regular (fun (_ : E) (_ : F) => (0 : ℝ)) :=
  ⟨fun _ _ => by simp, fun _ _ _ _ => by
    rw [sub_self, abs_zero]
    exact add_nonneg (shiftDistance_nonneg _ _) (shiftDistance_nonneg _ _)⟩

/-- The observations need be local only in the limit. -/
structure LocalSignal (Z : Copies μ ν) (S T : ℕ → Finset Site)
    (s : ℕ → SpinConfiguration → E) (t : ℕ → SpinConfiguration → F)
    (x : Ω → E) (y : Ω → F) : Prop where
  support : ∀ᶠ n in atTop, UniqueCFT.Transfer.Reads (S n) (s n) ∧
    UniqueCFT.Transfer.Reads (T n) (t n)
  left : Measurable[m] x
  right : Measurable[m] y
  first : ∀ᵐ ω ∂μ, Tendsto (fun n => s n (Z.sample n ω).1) atTop (𝓝 (x ω))
  second : ∀ᵐ ω ∂μ, Tendsto (fun n => t n (Z.sample n ω).2) atTop (𝓝 (y ω))

theorem LocalSignal.freeze (h : LocalSignal (m := m) Z S T s t x y) (hm : m ≤ mΩ)
    {g : ℕ → E → F → ℝ} (hg : ∀ n, Regular (g n)) :
    ∃ v : ℕ → Lp ℝ 2 μ, (∀ n, v n ∈ lpMeas ℝ ℝ m 2 μ) ∧
      Tendsto (fun n => testVector Z S T s t n (g n) - v n) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : Measurable[m] (fun ω => g n (x ω) (y ω)) :=
    (hg n).continuous.measurable.comp (h.left.prodMk h.right)
  choose v hv _ he using fun n => bounded_lpMeas (μ := μ) hm zero_le_one (hmeas n)
    (fun _ => (hg n).bound _ _)
  let D (n : ℕ) := testVector Z S T s t n (g n) - v n
  have hd (n : ℕ) : D n =ᵐ[μ] (fun ω =>
      evaluate Z S T s t Prod.snd n (g n) ω - g n (x ω) (y ω)) := by
    filter_upwards [Lp.coeFn_sub (testVector Z S T s t n (g n)) (v n),
      testVector_ae Z S T s t n (g n), he n] with ω hω h₁ h₂
    simp only [D, hω, Pi.sub_apply, h₁, h₂]
  refine ⟨v, hv, tendsto_L2_of_bound (K := 2) ?_ ?_⟩
  · intro n
    filter_upwards [hd n] with ω hω
    rw [hω]
    exact (abs_sub _ _).trans ((add_le_add ((hg n).bound _ _) ((hg n).bound _ _)).trans_eq
      (by norm_num))
  filter_upwards [ae_all_iff.mpr hd, h.first, h.second, Lp.coeFn_zero ℝ 2 μ]
    with ω hω hx hy hz
  rw [hz]
  change Tendsto (fun n => D n ω) atTop (𝓝 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  have ht := (shiftDistance_tendsto hx).add (shiftDistance_tendsto hy)
  rw [zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [h.support] with n hn
  rw [hω n]
  simp only [evaluate, readingAt, hn.1.record_eq, hn.2.record_eq]
  exact (hg n).shift _ _ _ _

theorem LocalSignal.approximate (h : LocalSignal (m := m) Z S T s t x y) (hm : m ≤ mΩ)
    {w : ℕ → Lp ℝ 2 μ} {u : Lp ℝ 2 μ} (ht : Tendsto w atTop (𝓝 u))
    {C ε δ : ℝ} (he : 0 < ε) (hd : δ ≤ (ε / 3)^2)
    (hu : ∀ᶠ n in atTop, ∃ g : E → F → ℝ, Regular g ∧
      dist (w n) (C • testVector Z S T s t n g)^2 ≤ δ) :
    ∃ v ∈ lpMeas ℝ ℝ m 2 μ, dist u v < ε := by
  classical
  let B (n : ℕ) (g : E → F → ℝ) := dist (w n) (C • testVector Z S T s t n g)^2 ≤ δ
  have hex (n : ℕ) : ∃ g, Regular g ∧ ((∃ j, Regular j ∧ B n j) → B n g) := by
    by_cases hp : ∃ j, Regular j ∧ B n j
    · obtain ⟨g, hg, hb⟩ := hp
      exact ⟨g, hg, fun _ => hb⟩
    exact ⟨_, regular_zero, fun h => (hp h).elim⟩
  choose g hg hb using hex
  obtain ⟨v, hv, hv'⟩ := h.freeze hm hg
  have hsm := hv'.const_smul C
  simp only [smul_zero, smul_sub] at hsm
  have he' : 0 < ε / 3 := by linarith
  obtain ⟨n, hn, h₁, h₂⟩ := (hu.and ((Metric.tendsto_nhds.mp ht _ he').and
    (Metric.tendsto_nhds.mp hsm _ he'))).exists
  have h₃ := le_of_sq_le_sq ((hb n hn).trans hd) he'.le
  rw [dist_zero_right, ← dist_eq_norm] at h₂
  refine ⟨C • v n, Submodule.smul_mem _ _ (hv n), ?_⟩
  rw [dist_comm] at h₁
  exact (dist_triangle _ (w n) _).trans_lt ((add_lt_add_of_lt_of_le h₁
    ((dist_triangle _ _ _).trans (add_le_add h₃ h₂.le))).trans_eq (by ring))

omit [IsProbabilityMeasure μ] in
lemma local_of_approximation (hm : m ≤ mΩ) {u : Lp ℝ 2 μ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ v ∈ lpMeas ℝ ℝ m 2 μ, dist u v < ε) :
    u ∈ lpMeas ℝ ℝ m 2 μ := by
  have hc : IsClosed {v : Lp ℝ 2 μ | AEStronglyMeasurable[m] v μ} :=
    isClosed_aestronglyMeasurable hm
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  change u ∈ {v : Lp ℝ 2 μ | AEStronglyMeasurable[m] v μ}
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε he
  obtain ⟨v, hv, hd⟩ := h ε he
  exact ⟨v, mem_lpMeas_iff_aestronglyMeasurable.mp hv, hd⟩

end UniqueCFT.Report.Collar
end
