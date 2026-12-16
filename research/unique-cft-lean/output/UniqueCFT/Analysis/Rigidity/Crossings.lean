module

public import UniqueCFT.Analysis.Rigidity.NormalSegments
public import UniqueCFT.Analysis.Rigidity.ContractionCompare
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! A finite sum of nonnegative monomials in transverse blocks.
Erase all blocks below a common threshold, possibly a different
subset at each point. Every monomial loses a factor and no monomial
grows along the segment. This treats singular intersections without
requiring a continuous choice of the closest component. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric Finset
open scoped Topology Classical

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype κ]

structure Crossings (ι κ E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  P : ι → E →L[ℝ] E
  proj : ∀ i x, P i (P i x) = P i x
  separate : ∀ i j, i ≠ j → ∀ x, P i (P j x) = 0
  n : κ → ι → ℕ
  active : ∀ k, ∃ i, 0 < n k i

namespace Crossings

private theorem small_factor {n : ι → ℕ} (hn : ∃ i, 0 < n i) {u : ι → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (he : (∏ i, u i ^ n i) ≤ t ^ (∑ i, n i)) :
    ∃ i, 0 < n i ∧ u i ≤ t := by
  by_contra! h
  obtain ⟨i,hi⟩ := hn
  have hlt (j : ι) (hj : 0 < n j) : t^(n j) < u j^(n j) :=
    pow_lt_pow_left₀ (h j hj) ht hj.ne'
  rw [← prod_pow_eq_pow_sum] at he
  rcases ht.eq_or_lt with hz | hp
  · subst t
    rw [prod_eq_zero (f := fun j => (0:ℝ)^n j) (mem_univ i) (zero_pow hi.ne')] at he
    refine (prod_pos (f := fun j => u j^(n j)) (s := univ) ?_).not_ge he
    intro j _
    rcases (Nat.zero_le (n j)).eq_or_lt with h₀ | h₀
    · rw [← h₀,pow_zero]
      exact one_pos
    exact pow_pos (h j h₀) _
  refine (prod_lt_prod₀ (f := fun j => t^(n j)) (g := fun j => u j^(n j))
    (fun _ _ => by positivity) ?_ ⟨i,mem_univ i,hlt i hi⟩).not_ge he
  intro j _
  rcases (Nat.zero_le (n j)).eq_or_lt with h₀ | h₀
  · rw [← h₀,pow_zero,pow_zero]
  exact (hlt j h₀).le

variable (d : Crossings ι κ E)

def degree (k : κ) := ∑ i, d.n k i

def N := univ.sup d.degree + 1

theorem positive : 0 < d.N := Nat.succ_pos _

def α := (d.N:ℝ)⁻¹

theorem exponent : d.α ∈ Ioc (0:ℝ) 1 := by
  have hn : (1:ℝ) ≤ d.N := by exact_mod_cast Nat.one_le_of_lt d.positive
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hn),inv_le_one_of_one_le₀ hn⟩

def term (k : κ) (x : E) := ∏ i, ‖d.P i x‖^(d.n k i)

def cost (x : E) := ∑ k, d.term k x

omit [Fintype κ] in
theorem term_nonneg (k : κ) (x : E) : 0 ≤ d.term k x :=
  prod_nonneg fun _ _ => by positivity

theorem nonneg (x : E) : 0 ≤ d.cost x := sum_nonneg fun k _ => d.term_nonneg k x

theorem zero : d.cost 0 = 0 := by
  apply sum_eq_zero
  intro k _
  obtain ⟨i,hi⟩ := d.active k
  exact prod_eq_zero (mem_univ i) (by rw [map_zero,norm_zero,zero_pow hi.ne'])

theorem continuous : Continuous d.cost := by
  unfold cost term
  fun_prop

theorem mono {x y : E} (h : ∀ i, ‖d.P i y‖ ≤ ‖d.P i x‖) : d.cost y ≤ d.cost x := by
  exact sum_le_sum fun k _ => prod_le_prod₀ (fun _ _ => by positivity)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _)

def threshold (x : E) := d.cost x ^ d.α

def mask (x : E) := univ.filter (fun i => ‖d.P i x‖ ≤ d.threshold x)

def cut (x : E) := ∑ i ∈ d.mask x, d.P i x

theorem projection (i : ι) (x : E) :
    d.P i (d.cut x) = if i ∈ d.mask x then d.P i x else 0 := by
  rw [cut,map_sum]
  by_cases hi : i ∈ d.mask x
  · rw [ite_eq_left hi,sum_eq_single_of_mem i hi,d.proj]
    exact fun j _ hj => d.separate i j (Ne.symm hj) x
  rw [ite_eq_right hi]
  apply sum_eq_zero
  exact fun j hj => d.separate i j (fun he => hi (he.symm ▸ hj)) x

theorem erased (x : E) (hx : d.cost x ≤ 1) : d.cost (x-d.cut x) = 0 := by
  apply sum_eq_zero
  intro k _
  have ht : 0 ≤ d.threshold x := Real.rpow_nonneg (d.nonneg x) _
  have hu : d.threshold x ≤ 1 := Real.rpow_le_one (d.nonneg x) hx d.exponent.1.le
  have he : d.term k x ≤ d.threshold x ^ d.degree k := by
    have hn : d.degree k ≤ d.N := (le_sup (f := d.degree) (mem_univ k)).trans (Nat.le_succ _)
    refine (single_le_sum (f := fun k => d.term k x)
      (fun j _ => d.term_nonneg j x) (mem_univ k)).trans ?_
    have h₀ : d.threshold x ^ d.N = d.cost x :=
      Real.rpow_inv_natCast_pow (d.nonneg x) d.positive.ne'
    exact h₀.symm.le.trans (pow_le_pow_of_le_one ht hu hn)
  obtain ⟨i,hi,hle⟩ := small_factor (u := fun j => ‖d.P j x‖) (d.active k) ht he
  have hm : i ∈ d.mask x := mem_filter.mpr ⟨mem_univ _,hle⟩
  exact prod_eq_zero (mem_univ i) (by
    rw [map_sub,d.projection,ite_eq_left hm,sub_self,norm_zero,zero_pow hi.ne'])

theorem cut_norm (x : E) : ‖d.cut x‖ ≤ Fintype.card ι * d.threshold x := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _
    (fun i hi => (mem_filter.mp hi).2)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
    (Real.rpow_nonneg (d.nonneg _) _)

theorem cut_limit : Tendsto d.cut (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt d.threshold 0 :=
    d.continuous.continuousAt.rpow_const (Or.inr d.exponent.1.le)
  have ht : Tendsto (fun x => (Fintype.card ι:ℝ)*d.threshold x) (𝓝 0) (𝓝 0) := by
    simpa only [threshold,d.zero,Real.zero_rpow d.exponent.1.ne',mul_zero] using
      h.tendsto.const_mul (Fintype.card ι:ℝ)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) d.cut_norm ht)

theorem localContraction : LocalContraction d.cost := by
  let D := max 1 (Fintype.card ι:ℝ)
  have hd : 1 ≤ D := le_max_left _ _
  refine LocalContraction.segments hd d.exponent d.cut_limit ?_
  filter_upwards [d.continuous.continuousAt.eventually
    (eventually_le_nhds (show d.cost 0 < 1 by rw [d.zero]; exact zero_lt_one))] with x hx
  have hl := le_mul_of_one_le_left (d.nonneg x) hd
  refine ⟨d.erased x hx,(d.cut_norm x).trans (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (Real.rpow_nonneg (d.nonneg _) _)),?_⟩
  intro t ht
  constructor
  · exact (d.mono (fun i => by rw [map_smul]; exact TransverseOrder.norm_step ht _)).trans hl
  · refine (d.mono ?_).trans hl
    intro i
    rw [map_sub,map_smul,d.projection]
    split
    · rw [show d.P i x-t • d.P i x = (1-t) • d.P i x by rw [sub_smul,one_smul]]
      exact TransverseOrder.norm_step (show 1-t ∈ Icc (0:ℝ) 1 from
        ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩) _
    · rw [smul_zero,sub_zero]

theorem transport {F f : E → E} (hF : Straightens F) {C : ℝ} (hC : 1 ≤ C)
    (hc : ∀ᶠ x in 𝓝 (0:E), ‖f (F x)‖ ≤ C*d.cost x ∧ d.cost x ≤ C*‖f (F x)‖) :
    LocalContraction (fun x => ‖f x‖) := by
  apply LocalContraction.transport (F := F) _ (fun _ => norm_nonneg _) hF
  exact d.localContraction.compare d.nonneg (fun _ => norm_nonneg _) hC hc

end Crossings
end UniqueCFT.Rigidity
end
