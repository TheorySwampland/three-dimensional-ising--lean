module

public import UniqueCFT.Lattice.Report.Exterior
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! An everywhere continuous conditional law from screening of one
likelihood ratio per letter. A fixed reference letter suffices. The
screening assumption concerns the microscopic posterior in which the
target site itself is specified, as are all observed exterior sites. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Topology Classical

variable {I A : Type*} [Fintype A]

/-- Recover all the normalized probabilities stably from ratios against
a single reference. No lower bound depending on the probability of the
entire record enters the estimate. -/
theorem Law.ratio_bound (p q : Law A) (c : A) {ε : ℝ}
    (h : ∀ b, |p.mass b / p.mass c - q.mass b / q.mass c| ≤ ε) (b : A) :
    |p.mass b - q.mass b| ≤ (1 + Fintype.card A : ℝ) * ε := by
  let d := fun b => p.mass b / p.mass c - q.mass b / q.mass c
  have hd : |∑ a, d a| ≤ (Fintype.card A : ℝ) * ε := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun a _ => h a)
  have he : p.mass b - q.mass b = p.mass c * (d b - q.mass b * ∑ a, d a) := by
    have hp := p.positive c
    have hq := q.positive c
    simp only [d, Finset.sum_sub_distrib, ← Finset.sum_div, p.total, q.total]
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos (p.positive c)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (p.le_one c)).trans
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (q.positive b), add_mul, one_mul]
  exact add_le_add (h b) ((mul_le_of_le_one_left (abs_nonneg _) (q.le_one b)).trans hd)

namespace Instrument

variable (K : I → Instrument A) (ν : ProbabilityMeasure SpinConfiguration)
  {i : I}

/-- A strictly positive minimum for each fixed finite instrument, with
no reference to an infinite configuration having positive mass. -/
theorem floor (P : Instrument A) (b : A) :
    ∃ m > 0, ∀ σ, m ≤ (P.kernel σ).mass b := by
  let F := fun x : ↥P.sites → Bool => (P.kernel (Mixing.extendSpin P.sites x)).mass b
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  refine ⟨F x, Law.positive _ _, fun σ => ?_⟩
  exact (hx (P.sites.restrict σ) (Finset.mem_univ _)).trans_eq ((P.locality b).factor σ)

/-- Hidden-spin posterior mean of the likelihood ratio for changing
the target from c to b, with the reference report included. -/
def changeRatio (t : Finset I) (a : I → A) (i : I) (c b : A) : ℝ :=
  (∫ σ, likelihood K t a σ * ((K i).kernel σ).mass c *
    (((K i).kernel σ).mass b / ((K i).kernel σ).mass c) ∂ν.toMeasure) /
    (∫ σ, likelihood K t a σ * ((K i).kernel σ).mass c ∂ν.toMeasure)

theorem changeRatio_eq (t : Finset I) (a : I → A) (i : I) (c b : A) :
    changeRatio K ν t a i c b =
      (conditioned K ν t a (K i)).mass b / (conditioned K ν t a (K i)).mass c := by
  have he (σ) : likelihood K t a σ * ((K i).kernel σ).mass c *
      (((K i).kernel σ).mass b / ((K i).kernel σ).mass c) =
      likelihood K t a σ * ((K i).kernel σ).mass b := by
    rw [mul_assoc, mul_div_cancel₀ _ (((K i).kernel σ).positive c).ne']
  simp only [changeRatio, conditioned, he,
    div_div_div_cancel_right₀ (likelihood_integral_pos K ν t a).ne']

/-- Only uniform Cauchy control is used. A common exponential estimate
on variations of the posterior means is more than sufficient. -/
def Screens (s : ExteriorBox i) (c : A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ (a : I → A) (b : A),
    |changeRatio K ν (s.cells m) a i c b - changeRatio K ν (s.cells n) a i c b| ≤ ε

variable {K ν} {s : ExteriorBox i} {c : A}

theorem Screens.uniform (h : Screens K ν s c) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ (a : I → A) (b : A),
      dist ((conditioned K ν (s.cells m) a (K i)).mass b)
        ((conditioned K ν (s.cells n) a (K i)).mass b) < ε := by
  have hd : 0 < (1 + Fintype.card A : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _)
  obtain ⟨N, hN⟩ := h _ (div_pos (half_pos hε) hd)
  refine ⟨N, fun m hm n hn a b => ?_⟩
  rw [Real.dist_eq]
  refine (Law.ratio_bound _ _ c (ε := ε / 2 / (1 + Fintype.card A : ℝ))
    (fun b' => ?_) b).trans_lt ?_
  · simpa only [changeRatio_eq] using hN m hm n hn a b'
  · rw [mul_div_cancel₀ _ hd.ne']
    exact half_lt_self hε

theorem Screens.limit (h : Screens K ν s c) :
    ∃ Q : (I → A) → Law A, ∀ b, TendstoUniformly
      (fun n a => (conditioned K ν (s.cells n) a (K i)).mass b) (fun a => (Q a).mass b) atTop := by
  let p := fun n a b => (conditioned K ν (s.cells n) a (K i)).mass b
  have hc (a : I → A) (b : A) : CauchySeq (fun n => p n a b) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := h.uniform ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn a b⟩
  choose q hq using fun a b => cauchySeq_tendsto_of_complete (hc a b)
  have hpos (a : I → A) (b : A) : 0 < q a b := by
    obtain ⟨m, hm, hfloor⟩ := (K i).floor b
    exact hm.trans_le (ge_of_tendsto (hq a b) (Eventually.of_forall fun n =>
      conditioned_lower K ν (s.cells n) a (K i) hfloor))
  have htotal (a : I → A) : ∑ b, q a b = 1 := by
    have hl := tendsto_finsetSum Finset.univ (fun b _ => hq a b)
    simp only [p, Law.total] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  refine ⟨fun a => ⟨q a, hpos a, htotal a⟩, ?_⟩
  intro b
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := h.uniform _ (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro a
  have hdist := (hq a b).dist (tendsto_const_nhds (x := p n a b))
  exact (le_of_tendsto hdist ((eventually_ge_atTop N).mono fun m hm => (hN m hm n hn a b).le)).trans_lt
    (half_lt_self hε)

/-- A pointwise conditional law on every exterior table, continuous for
the product topology, and agreeing almost surely with the actual
conditional probabilities. -/
theorem Screens.continuous_version [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace A] [DiscreteTopology A] (h : Screens K ν s c) :
    ∃ Q : (I → A) → Law A, ∀ b, Continuous (fun a => (Q a).mass b) ∧
      TendstoUniformly (fun n a => (conditioned K ν (s.cells n) a (K i)).mass b)
        (fun a => (Q a).mass b) atTop ∧
      (fun a => (Q a).mass b) =ᵐ[table K ν]
        (table K ν)[{x : I → A | x i = b}.indicator (fun _ => (1 : ℝ)) |
          cylinderEvents {j | j ≠ i}] := by
  have := ((K i).kernel (fun _ => false)).nonempty
  obtain ⟨Q, hQ⟩ := h.limit
  refine ⟨Q, fun b => ⟨(hQ b).continuous (Eventually.of_forall
    (fun n => (reads_conditioned K ν (s.cells n) i b).continuous)).frequently, hQ b, ?_⟩⟩
  filter_upwards [conditioned_tendsto_ae K ν b s] with x hx
  exact tendsto_nhds_unique ((hQ b).tendsto_at x) hx

end Instrument
end UniqueCFT.Report
end
