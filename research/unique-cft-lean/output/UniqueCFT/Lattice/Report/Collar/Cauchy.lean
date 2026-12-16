module

public import UniqueCFT.Lattice.Report.Collar.Mixed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strong convergence by testing a difference against one approximant
at each of the two scales. No compactness of a space of tests is used. -/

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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : CriticalState} {Z : Copies μ ν} {S T : ℕ → Finset Site}
    {E F : Type*} {s : ℕ → SpinConfiguration → E} {t : ℕ → SpinConfiguration → F}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One tolerance permits a separate approximating vector at each
scale. The scalar mixed pairing is required only for diverging scales. -/
def Estimated (W : ℕ → H) (δ : ℝ) : Prop :=
  ∃ V : ℕ → H, (∀ᶠ n in atTop, dist (W n) (V n) ^ 2 ≤ δ) ∧
    ∀ a b : ℕ → ℕ, Tendsto a atTop atTop → Tendsto b atTop atTop →
      Tendsto (fun n => ⟪W (a n) - W (b n), V (a n)⟫) atTop (𝓝 0)

lemma comparing_estimates (x y p q : H) :
    dist x y ^ 2 ≤ 2 * dist x p ^ 2 + 2 * dist y q ^ 2 +
      2 * (⟪x - y, p⟫ + ⟪y - x, q⟫) := by
  have hu := norm_sub_sq_real (x-y) (p-q)
  rw [show x-y-(p-q) = x-p-(y-q) by abel, inner_sub_right,
    inner_sub_left, inner_sub_left] at hu
  have hv := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (x-p) (y-q)) 2
  simp only [dist_eq_norm, inner_sub_left]
  linarith only [hu, hv, sq_nonneg (‖p - q‖), sq_nonneg (‖x-p‖ - ‖y-q‖)]

theorem cauchy_of_estimated {W : ℕ → H} (h : ∀ δ : ℝ, 0 < δ → Estimated W δ) :
    CauchySeq W := by
  rw [Metric.cauchySeq_iff]
  intro ε he
  by_contra! hbad
  choose a ha b hb hsep using hbad
  have ta : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
  have tb : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
  obtain ⟨V, hv, hm⟩ := h (ε^2/10) (by positivity)
  obtain ⟨n, hx, hy, h₁, h₂⟩ := ((ta.eventually hv).and ((tb.eventually hv).and
    (((hm a b ta tb).eventually_lt_const (show 0 < ε^2/10 by positivity)).and
      ((hm b a tb ta).eventually_lt_const (show 0 < ε^2/10 by positivity))))).exists
  have hd := comparing_estimates (W (a n)) (W (b n)) (V (a n)) (V (b n))
  linarith only [pow_le_pow_left₀ he.le (hsep n) 2, hx, hy, h₁, h₂, hd, sq_pos_of_pos he]

theorem limit_of_estimated {C : ℝ} (hc : 0 ≤ C)
    (hcr : ∀ᶠ n in atTop, CrossRatioBound (pair ν.val (S n) (T n)) C)
    (h : ∀ δ : ℝ, 0 < δ → Estimated (remoteVector Z S T) δ) :
    ∃ K, Entropy.Transfer.DensityLimit (Z.draw ν S T) C K := by
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete (cauchy_of_estimated h)
  exact ⟨K, Draw.limit_of_strong _ (fun _ => Entropy.Transfer.pair_nonneg ν.val)
    (fun _ => Entropy.Transfer.sum_pair ν.val _ _) hc hcr hK⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

theorem Tracks.estimated (h : Tracks Z S T s t) {C : ℝ} (hc : 0 ≤ C)
    (hcr : ∀ᶠ n in atTop, CrossRatioBound (pair ν.val (S n) (T n)) C) {δ D : ℝ}
    (hu : ∀ᶠ n in atTop, ∃ g : E → F → ℝ, Regular g ∧
      dist (remoteVector Z S T n) (D • testVector Z S T s t n g) ^ 2 ≤ δ) :
    Estimated (remoteVector Z S T) δ := by
  classical
  let p (n : ℕ) (g : E → F → ℝ) := Regular g ∧
    dist (remoteVector Z S T n) (D • testVector Z S T s t n g) ^ 2 ≤ δ
  let g (n : ℕ) := if h : ∃ u, p n u then h.choose else fun _ _ => 0
  have hg : ∀ᶠ n in atTop, p n (g n) := by
    filter_upwards [hu] with n hn
    change ∃ u, p n u at hn
    rw [show g n = hn.choose by simp [g, hn]]
    exact hn.choose_spec
  refine ⟨fun n => D • testVector Z S T s t n (g n), hg.mono fun _ hn => hn.2, ?_⟩
  intro a b ha hb
  have hm := (h.mixed ha hb (g := g ∘ a)
    (ha.eventually (hg.mono fun _ hn => hn.1)) hc hcr).const_mul D
  rw [mul_zero] at hm
  exact hm.congr fun n => by rw [real_inner_smul_right]; rfl

end UniqueCFT.Report.Collar
end
