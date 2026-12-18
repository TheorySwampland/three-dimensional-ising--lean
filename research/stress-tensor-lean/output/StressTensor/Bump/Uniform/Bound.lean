module

public import StressTensor.Bump.Uniform.Perturb
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Uniform order for a pointwise bounded family. A violating sequence,
rescaled to have fixed nonzero size after evaluation, would converge to
zero as a sequence of test functions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump.Uniform

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

variable {K : Set (Point 2)} {tf : Bool} {ι : Type*} {L : ι → Reading}

/-- Neither the individual orders nor their bounds have to be uniform. -/
theorem uniform_bound (hK : IsCompact K) (hL : ∀ i, LinearOn (L i) K tf)
    (ho : ∀ i, FiniteOrder (L i) K tf)
    (hb : ∀ H, Test K tf H → ∃ C : ℝ, ∀ i, |L i H| ≤ C) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i, Estimate (L i) K tf N C := by
  obtain ⟨u, B, hB, hu⟩ := local_bound hK L hL ho hb
  have hu' : ∀ i, |L i (read u.val)| ≤ B := hu.self_of_nhds
  let M := 2 * B + 1
  have hM : 0 < M := by unfold M; positivity
  by_contra hbad
  have fail (n : ℕ) : ∃ i H, Test K tf H ∧ ∃ b : ℝ, 0 ≤ b ∧ Jets H n b ∧
      M * ((n : ℝ) + 1) * b < |L i H| := by
    by_contra! h
    exact hbad ⟨n, M * ((n : ℝ) + 1), by positivity, h⟩
  choose i H hH b hpos hjet hlarge using fail
  have hV (n) : 0 < |L (i n) (H n)| :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (hpos n)) (hlarge n)
  let a := fun n => M / |L (i n) (H n)|
  have ha (n) : 0 ≤ a n := (div_pos hM (hV n)).le
  have hs (n) : a n * b n ≤ 1 / ((n : ℝ) + 1) := by
    unfold a
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (hV n) (by positivity), one_mul, mul_right_comm]
    exact (hlarge n).le
  obtain ⟨n, hn⟩ := ((tendsto_perturb hK u hH ha hjet hs).eventually hu).exists
  have hw := hn (i n)
  change |L (i n) (fun x => read u.val x - (-(a n)) • H n x)| ≤ B at hw
  rw [hL _ _ _ (read_test hK u) (hH n), neg_mul, sub_neg_eq_add] at hw
  have hh : M ≤ B + B := by
    calc
      M = |a n * L (i n) (H n)| := by
        rw [abs_mul, abs_of_nonneg (ha n)]
        exact (div_mul_cancel₀ _ (hV n).ne').symm
      _ = |L (i n) (read u.val) + a n * L (i n) (H n) - L (i n) (read u.val)| := by
        rw [add_sub_cancel_left]
      _ ≤ B + B := (abs_sub _ _).trans (add_le_add hw (hu' _))
  unfold M at hh
  linarith only [hh]

theorem estimate_limit {S : Reading} {l : Filter ι} [l.NeBot] {N : ℕ} {C : ℝ}
    (h : ∀ i, Estimate (L i) K tf N C)
    (ht : ∀ H, Test K tf H → Tendsto (fun i => L i H) l (𝓝 (S H))) :
    Estimate S K tf N C :=
  fun H hH b hb hj => le_of_tendsto (ht H hH).abs (.of_forall fun i => h i H hH b hb hj)

theorem linear_limit {S : Reading} {l : Filter ι} [l.NeBot]
    (h : ∀ i, LinearOn (L i) K tf)
    (ht : ∀ H, Test K tf H → Tendsto (fun i => L i H) l (𝓝 (S H))) :
    LinearOn S K tf := by
  intro F G hF hG c
  exact tendsto_nhds_unique (ht _ (hF.sub hG c))
    (((ht _ hF).sub ((ht _ hG).const_mul c)).congr fun i => (h i F G hF hG c).symm)

/-- Sequence version. Convergence provides pointwise boundedness. -/
theorem finite_order_limit {U : ℕ → Reading} {S : Reading} (hK : IsCompact K)
    (hL : ∀ i, LinearOn (U i) K tf) (ho : ∀ i, FiniteOrder (U i) K tf)
    (ht : ∀ H, Test K tf H → Tendsto (fun i => U i H) atTop (𝓝 (S H))) :
    FiniteOrder S K tf := by
  have hb (H) (hH : Test K tf H) : ∃ C : ℝ, ∀ i, |U i H| ≤ C := by
    obtain ⟨C, hC⟩ := (ht H hH).abs.bddAbove_range
    exact ⟨C, fun i => hC (Set.mem_range_self i)⟩
  obtain ⟨N, C, hC, h⟩ := uniform_bound hK hL ho hb
  exact ⟨N, C, hC, estimate_limit h ht⟩

end StressTensor.Bump.Uniform
end
