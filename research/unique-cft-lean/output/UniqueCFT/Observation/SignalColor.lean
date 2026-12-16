module

public import UniqueCFT.Observation.SignalPredictor

/-! Combining blocks of the same size. Distinct colors may overlap through
their readout neighborhoods, but each site belongs to just one block. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal

open scoped Finset

variable {Ω I B C A : Type*} [Fintype I]

/-- The replica overlap associated to arbitrary site predictors. -/
def pairOverlap (w : I → ℝ) (H : I → Ω → ℝ) (z : Ω × Ω) : ℝ :=
  ∑ i, w i * pairValue H i z

/-- A colored partition of sites. Empty blocks can be used to pad a
color so that one common finite index type works for every color. -/
structure Coloring (I C B : Type*) where
  sites : C → B → Finset I
  cover : ∀ i, ∃! j : C × B, i ∈ sites j.1 j.2

namespace Coloring

variable [Fintype B] [Fintype C] (P : Coloring I C B)

theorem sum_sites (f : I → ℝ) :
    (∑ c, ∑ b, ∑ i ∈ P.sites c b, f i) = ∑ i, f i := by
  classical
  have he (j : C × B) :
      (∑ i ∈ P.sites j.1 j.2, f i) =
        ∑ i, if i ∈ P.sites j.1 j.2 then f i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [← Fintype.sum_prod_type (fun j : C × B => ∑ i ∈ P.sites j.1 j.2, f i)]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨j, hj, hj'⟩ := P.cover i
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk =>
    ite_eq_right (fun h => hk (hj' _ h))), ite_eq_left hj]

theorem sum_blockDelta (w : I → ℝ) (H K : I → Ω → ℝ) (z : Ω × Ω) :
    (∑ c, ∑ b, blockDelta w H K (P.sites c b) z) = pairOverlap w H z - pairOverlap w K z := by
  unfold blockDelta pairOverlap
  rw [P.sum_sites]
  simp only [mul_sub, Finset.sum_sub_distrib]

omit [Fintype I] [Fintype C] in
/-- Cost estimate expressed with the number of blocks and the squared
envelope of one block, usable for rectangular as well as cubic tilings. -/
theorem color_cost_le (c : C) {d r m a : ℝ}
    (hm : ∀ b, (#(P.sites c b) : ℝ) ≤ m)
    (hcost : (Fintype.card B : ℝ) * (m * (d * (2 * r ^ 2))) ^ 2 ≤ a ^ 2) :
    ∑ b, ((#(P.sites c b) : ℝ) * (d * (2 * r ^ 2))) ^ 2 ≤ a ^ 2 := by
  refine le_trans ?_ hcost
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_pow, mul_pow m]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (hm b) _) (sq_nonneg _)

variable [Fintype Ω] (p : Ω → ℝ) (Z H K : I → Ω → ℝ) (w : I → ℝ)

/-- The cost is additive over colors by Hölder. The number of same-color
blocks enters only through the square root of the squared cost. -/
theorem subgaussian (R : C → B → Ω → A)
    (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    (hH : ∀ c b, ∀ i ∈ P.sites c b, Predicts p (Z i) (H i) (R c b))
    (hK : ∀ c b, ∀ i ∈ P.sites c b, Predicts p (Z i) (K i) (R c b))
    (hsep : ∀ c b b', b' ≠ b → ∀ ω τ, R c b ω = R c b τ → ∀ i ∈ P.sites c b',
      H i ω = H i τ ∧ K i ω = K i τ)
    {d r a : ℝ} (hw : ∀ i, |w i| ≤ d) (hbH : ∀ i ω, |H i ω| ≤ r)
    (hbK : ∀ i ω, |K i ω| ≤ r) (ha : 0 ≤ a)
    (hcost : ∀ c, ∑ b, ((#(P.sites c b) : ℝ) * (d * (2 * r ^ 2))) ^ 2 ≤ a ^ 2) :
    Subgaussian (pairWeight p) (fun z => pairOverlap w H z - pairOverlap w K z)
      ((Fintype.card C : ℝ) * a) := by
  have h := Subgaussian.sum Finset.univ
    (fun c z => ∑ b, blockDelta w H K (P.sites c b) z) (fun _ => a)
    (pairWeight_nonneg hp) (pairWeight_sum h1) (fun c _ =>
      blockDelta_subgaussian w H K p Z (P.sites c) (R c) hp h1 (hH c) (hK c) (hsep c)
        hw hbH hbK ha (hcost c))
  simpa only [P.sum_blockDelta, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

end Coloring

end UniqueCFT.Observation.Signal
end
