module

public import UniqueCFT.Lattice.Fusion.Profile

/-!
# A uniform single-arm estimate

The small-error comparison uses only a finite number of sampled shells.
All geometric inputs are ordinary inequalities on normalized two-point
functions in one finite graph.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ι κ : Type*} {D B : Finset V} {a b : V}
    {g : Graph V E} {p q K δ : ℝ} {N : ℕ}
    {S : Fin N → Finset ι} {z : ι → V} {r : ι → ℝ}

/-- The two-endpoint comparison data. The residual reference sector is
a positive mixture of ordinary two-point sectors. -/
structure Comparison (g : Graph V E) (D B : Finset V) (a b : V)
    (I : Finset κ) (x y : κ → V) (w : κ → ℝ) (p q : ℝ) (S : Fin N → Finset ι)
    (z : ι → V) (r : ι → ℝ) (K δ : ℝ) : Prop where
  inner : 0 < p
  outer : 0 < q
  domain : B ⊆ D
  terminals : ∀ v ∈ D, v ∉ B → v = a ∨ v = b
  nonneg : ∀ i ∈ I, 0 ≤ w i
  budget : ∑ i ∈ I, p * q * w i ≤ K
  residual : ∀ U ⊆ B, g.corrIn (D \ U) a b ≤
    ∑ i ∈ I, w i * g.corrIn (B \ U) (x i) (y i)
  marks : ∀ i j, j ∈ S i → z j ∈ B
  weights : ∀ i j, j ∈ S i → 0 < r j
  boundary : Factors g D a b p q S z r K δ
  ordinary : ∀ i ∈ I, Factors g B (x i) (y i) 1 (q^2) S z r K δ
  mass : ∀ i ∈ I, 1 / q^2 * g.corrIn B (x i) (y i) ≤ 2*K^3
  first : ∀ i ∈ I, ∀ j l, l ∈ S j →
    1 / q^2 * g.corrIn B (x i) (y i) - (2*K^2+K)*δ ≤
    (1 * g.corrIn B (x i) (z l) / r l) * (g.corrIn B (z l) (y i) / q^2)

def ReadingAccurate (N : ℕ) (K δ ε : ℝ) : Prop :=
  ∀ {V E ι κ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : Graph V E} {D B : Finset V} {a b : V} {I : Finset κ} {x y : κ → V}
    {w : κ → ℝ} {p q : ℝ} {S : Fin N → Finset ι} {z : ι → V} {r : ι → ℝ},
    Comparison g D B a b I x y w p q S z r K δ →
      |p / q * g.corrIn D a b -
        wide (response S (fun i => p * g.corrIn D a (z i) / r i)
          (fun j => g.corrIn D (z j) b / q))| ≤ ε

theorem choose_reading {ε : ℝ} (hk : 1 ≤ K) (he : 0 < ε) :
    ∃ (N : ℕ) (δ : ℝ), 0 < N ∧ 0 < δ ∧ ReadingAccurate N K δ ε := by
  have hk' := zero_lt_one.trans_le hk
  obtain ⟨N, η, t, hn, hη, ht, h⟩ :=
    estimate_visit.{0} (show 0 < K * (2*K^3) by positivity) he
  let δ := η / (K * (2*K^2+K))
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : K * ((2*K^2+K)*δ) = η := by
    unfold δ
    field_simp
  refine ⟨N, δ, hn, hd, ?_⟩
  intro V E ι κ _ _ _ _ g D B a b I x y w p q S z r hc
  let X (i : Fin N) := sample (S i) z r
  let L := sector g D a b p q
  let M (i : κ) := sector g B (x i) (y i) 1 (q^2)
  let W (i : κ) := p * q * w i
  let R := blend I W M
  have hp := hc.inner
  have hq := hc.outer
  have hu : VisitBound L X (K * (2*K^3)) η := by
    have hu' := visit_of_factors hc.boundary hp.le hq.le hc.weights
    refine ⟨hu'.mono, fun i => (hu'.diag i).trans
      (le_mul_of_one_le_left (by positivity) hk), fun i j hij => (hu'.pair i j hij).trans ?_⟩
    exact add_le_add le_rfl ((le_mul_of_one_le_left (by positivity) hk).trans_eq hδ)
  have hv : Concentrated R X (K * (2*K^3)) η := by
    rw [← hδ]
    exact blend_concentrated (I := I) (w := W) (N := M) (by positivity) (by positivity)
      (fun i hi => mul_nonneg (by positivity) (hc.nonneg i hi)) hc.budget
      (fun i hi => concentrated_of_factors (hc.ordinary i hi) zero_le_one (sq_nonneg _)
        hc.weights (hc.mass i hi) (hc.first i hi))
  have ha : Detector B (paired X) :=
    Detector.paired_mem fun i => detector_sample (hc.marks i) (hc.weights i)
  have hl : L (fun ω => Real.exp (-(t * paired X ω))) ≤
      R (fun ω => Real.exp (-(t * paired X ω))) := by
    have h' := Detector.laplace g I x y w ha hc.domain hc.terminals hc.nonneg hc.residual ht.le
    apply (mul_le_mul_of_nonneg_left h' (div_nonneg hp.le hq.le)).trans_eq
    rw [Finset.mul_sum, show R = _ from rfl, blend_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold W M
    rw [sector_apply]
    field_simp
  have hh := h L R X hu hv ha.nonneg hl
  rw [map_paired] at hh
  simp only [L, X, sector_sample] at hh
  rw [sector_apply, leg_one] at hh
  exact hh

end UniqueCFT.Fusion

end
