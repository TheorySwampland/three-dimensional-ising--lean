module

public import UniqueCFT.Entropy.Kosaki.Finiteness
public import UniqueCFT.Entropy.Mutual.ProductReference
public import UniqueCFT.Entropy.Mutual.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The entropy comparison for pairs of finite regions with varying
alphabets. The outer hypothesis concerns bounded tests against the true
product, even when that product does not dominate the joint density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Matrix MeasureTheory Set Mutual
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker Topology

/-- A scalar change of the reference is absorbed by rescaling the test. -/
theorem objective_scaled {ι : Type*} [Fintype ι] (ρ σ X : Matrix ι ι ℝ)
    {a : ℝ} (ha : 0 < a) (t : ℝ) :
    objective ρ (a • σ) t X = a⁻¹ * objective ρ σ (t / a) (a • X) := by
  simp only [objective, transpose_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  field_simp

variable {I J : ℕ → Type*}
    [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
    {ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ} {C : ℝ} {L G : ℝ → ℝ}

/-- Each desired lower value can be approached by inner tests. -/
def InnerComparison (ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ) (L : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ η : ℝ, 0 < η →
    ∃ X : ∀ n, Matrix (I n × J n) (I n × J n) ℝ,
      ∀ᶠ n in atTop, L t - η ≤ objective (ρ n) (product (ρ n)) t (X n)

/-- The outer comparison tests only sequences with a uniform operator
norm bound. There is no limit requirement on individual optimizing tests. -/
def OuterComparison (ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ X : ∀ n, Matrix (I n × J n) (I n × J n) ℝ,
    (∃ B : ℝ, ∀ n, ‖X n‖ ≤ B) → ∀ η : ℝ, 0 < η →
      ∀ᶠ n in atTop, objective (ρ n) (product (ρ n)) t (X n) ≤ G t + η

theorem product_tests (hρ : ∀ n, (ρ n).PosSemidef) (hr : ∀ n, (ρ n).trace = 1) :
    TestSequence (fun n => value (ρ n) (product (ρ n))) where
  integrable n := integrableOn_product (hρ n) (hr n)
  lower n _ ht := value_ge (hρ n) (product_posSemidef (hρ n)) (hr n) (trace_product (hr n)) ht
  upper n _ ht := value_le (hρ n) (product_posSemidef (hρ n)) (hr n) ht

theorem InnerComparison.le_liminf (h : InnerComparison ρ L)
    (hρ : ∀ n, (ρ n).PosSemidef) (hr : ∀ n, (ρ n).trace = 1)
    (t : ℝ) (ht : 0 < t) :
    L t ≤ liminf (fun n => value (ρ n) (product (ρ n)) t) atTop := by
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun n => value (ρ n) (product (ρ n)) t) :=
    isBoundedUnder_of_eventually_le (.of_forall fun n => (product_tests hρ hr).upper n t ht)
  refine le_of_forall_pos_le_add fun η hη => ?_
  rw [← sub_le_iff_le_add]
  apply le_liminf_of_le hu.isCoboundedUnder_ge
  obtain ⟨X, hX⟩ := h t ht η hη
  filter_upwards [hX] with n hn
  exact hn.trans (objective_le_value (hρ n) (product_posSemidef (hρ n)) ht _)

theorem InnerComparison.integrable (h : InnerComparison ρ L)
    (hρ : ∀ n, (ρ n).PosSemidef) (hr : ∀ n, (ρ n).trace = 1)
    (hb : ∀ n, ProductBound (ρ n) C)
    (hm : AEStronglyMeasurable (integrand L) (volume.restrict (Ioi 0)))
    (hp : ∀ t : ℝ, 0 < t → 1 / (1 + t) ≤ L t) :
    IntegrableOn (integrand L) (Ioi 0) := by
  refine (product_tests hρ hr).integrableOn_limit (C := Real.log C) hm hp
    (h.le_liminf hρ hr) (.of_forall fun n => ?_)
  have hu := (hb n).info_le (hρ n) (hr n)
  rw [info_eq_relativeEntropy (hρ n) (hr n)] at hu
  exact hu

theorem OuterComparison.regularize (h : OuterComparison ρ G)
    (hρ : ∀ n, (ρ n).PosSemidef) (hr : ∀ n, (ρ n).trace = 1)
    (hb : ∀ n, ProductBound (ρ n) C) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Nonempty (UpperComparison (fun n => info (ρ n)) G ((1 - ε) ^ 2)) := by
  have hc : 0 < C := zero_lt_one.trans_le ((hb 0).one_le (hr 0))
  have hu : ε ≤ 1 := by linarith
  have ha : 0 < (1 - ε) ^ 2 := pow_pos (by linarith) _
  unfold ProductBound at hb
  choose τ₁ τ₂ h₁ ht₁ h₂ ht₂ hd using hb
  let χ (n : ℕ) := reference (ρ n) (τ₁ n) (τ₂ n) ε
  have hχ (n : ℕ) : (χ n).PosSemidef := reference_posSemidef (hρ n) (h₁ n) (h₂ n) hε.le hu
  have hc' : 0 < C / ε ^ 2 := by positivity
  have htest : TestSequence (fun n => value (ρ n) (χ n)) :=
    ⟨fun n => integrableOn_reference (hρ n) (hr n) (h₁ n) (h₂ n) hc.le (hd n) hε hu,
      fun n _ ht => value_ge (hρ n) (hχ n) (hr n) (trace_reference (hr n) (ht₁ n) (ht₂ n)) ht,
      fun n _ ht => value_le (hρ n) (hχ n) (hr n) ht⟩
  refine ⟨⟨_, htest, C / ε ^ 2, ?_, ?_, ?_⟩⟩
  · exact fun n _ ht => value_le_of_domination (hρ n) (hr n) hc'
      (le_reference (hρ n) (h₁ n) (h₂ n) hc.le (hd n) hε hu) ht
  · exact fun n => info_le_reference (hρ n) (hr n) (h₁ n) (ht₁ n) (h₂ n) (ht₂ n)
      hc.le (hd n) hε hu
  · intro t ht
    choose X hX hx using fun n => exists_reference_test (hρ n) (h₁ n) (h₂ n)
      hc.le (hd n) hε hu ht
    let a := (1 - ε) ^ 2
    have hnorm : ∃ B : ℝ, ∀ n, ‖a • X n‖ ≤ B := by
      refine ⟨‖a‖ * (Real.sqrt (C / ε ^ 2) / (2 * Real.sqrt t)), fun n => ?_⟩
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hX n) (norm_nonneg _)
    have hl : IsBoundedUnder (· ≥ ·) atTop (fun n => value (ρ n) (χ n) t) :=
      isBoundedUnder_of_eventually_ge (.of_forall fun n => htest.lower n t ht)
    refine le_of_forall_pos_le_add fun η hη => ?_
    apply limsup_le_of_le hl.isCoboundedUnder_le
    filter_upwards [h (t / a) (div_pos ht ha) (fun n => a • X n)
      hnorm (a * η) (mul_pos ha hη)] with n hn
    refine (hx n).trans ?_
    rw [objective_scaled _ _ _ ha, scaledReference]
    have hmn := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr ha.le)
    rwa [mul_add, inv_mul_cancel_left₀ ha.ne'] at hmn

/-- The exact finite mutual informations are squeezed between the two
limiting entropy integrals. The outer integral is finite, for example
by applying the inner comparison in a larger pair of regions. -/
theorem matrix_info_sandwich (hρ : ∀ n, (ρ n).PosSemidef) (hr : ∀ n, (ρ n).trace = 1)
    (hb : ∀ n, ProductBound (ρ n) C) (hL : IntegrableOn (integrand L) (Ioi 0))
    (hG : IntegrableOn (integrand G) (Ioi 0))
    (hinner : InnerComparison ρ L) (houter : OuterComparison ρ G) :
    entropyIntegral L ≤ liminf (fun n => info (ρ n)) atTop ∧
      liminf (fun n => info (ρ n)) atTop ≤ limsup (fun n => info (ρ n)) atTop ∧
      limsup (fun n => info (ρ n)) atTop ≤ entropyIntegral G :=
  entropy_sandwich (product_tests hρ hr) (fun n => (info_eq_relativeEntropy (hρ n) (hr n)).ge)
    hL hG (hinner.le_liminf hρ hr) (houter.regularize hρ hr hb)

/-- If inner and outer tests describe the same limiting value, the
mutual information converges, with integrability supplied by Fatou. -/
theorem matrix_info_tendsto (hρ : ∀ n, (ρ n).PosSemidef) (hr : ∀ n, (ρ n).trace = 1)
    (hb : ∀ n, ProductBound (ρ n) C)
    (hm : AEStronglyMeasurable (integrand G) (volume.restrict (Ioi 0)))
    (hp : ∀ t : ℝ, 0 < t → 1 / (1 + t) ≤ G t)
    (hinner : InnerComparison ρ G) (houter : OuterComparison ρ G) :
    Tendsto (fun n => info (ρ n)) atTop (𝓝 (entropyIntegral G)) := by
  have hi := hinner.integrable hρ hr hb hm hp
  obtain ⟨hl, _, hu⟩ := matrix_info_sandwich hρ hr hb hi hi hinner houter
  apply tendsto_order.mpr
  constructor
  · exact fun _ hx => eventually_lt_of_lt_liminf (hx.trans_le hl)
      (isBoundedUnder_of_eventually_ge (.of_forall fun n => info_nonneg (hρ n) (hr n)))
  · exact fun _ hx => eventually_lt_of_limsup_lt (hu.trans_lt hx)
      (isBoundedUnder_of_eventually_le (.of_forall fun n => (hb n).info_le (hρ n) (hr n)))

end UniqueCFT.Entropy.Kosaki
end
