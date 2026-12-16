module

public import IsingI.Barrier.Tangent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The minimizing field on a separator

Stationarity is tested against the coordinate directions allowed by the
nonnegative cone. The strict supporting plane inequality makes these
conditions sufficient for strict minimality.
-/

@[expose] public section
noncomputable section
namespace IsingI.Barrier
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open Filter Set
open scoped Classical Topology

variable {V : Type*} [Fintype V]

/-- Nonnegative fields supported on the separator. -/
def cone (F : Set V) : Set (V → ℝ) :=
  {b | 0 ≤ b ∧ ∀ i, i ∉ F → b i = 0}

/-- Complementarity at the minimizing field on the separator. -/
structure Optimum (K : V → V → ℝ) (H : V → ℝ) (F : Set V) (b : V → ℝ) : Prop where
  feasible : b ∈ cone F
  nonpos : ∀ i ∈ F, mean K (H - b) i ≤ 0
  active : ∀ i, 0 < b i → mean K (H - b) i = 0

variable {K J : V → V → ℝ} {H b c : V → ℝ} {F : Set V}

theorem Optimum.support (ho : Optimum K H F b) {i : V} (h : 0 < b i) : i ∈ F := by
  by_contra hi
  exact h.ne' (ho.feasible.2 i hi)

theorem Optimum.product (ho : Optimum K H F b) (i : V) :
    b i * mean K (H - b) i = 0 := by
  rcases (show 0 ≤ b i from ho.feasible.1 i).eq_or_lt with e | h
  · rw [← e, zero_mul]
  rw [ho.active i h, mul_zero]

private theorem variation (hmin : IsMinOn (fun x => P K (H - x)) (cone F) b)
    (a : V → ℝ) (ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), b - t • a ∈ cone F) :
    0 ≤ ∑ i, a i * mean K (H - b) i := by
  have hd := hasDerivAt_P K (H - b) a 0
  simp only [zero_smul, add_zero] at hd
  apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
  filter_upwards [ha, self_mem_nhdsWithin] with t ht hp
  rw [slope_def_field, zero_smul, add_zero, sub_zero]
  apply div_nonneg _ (show 0 < t from hp).le
  apply sub_nonneg.mpr
  have he : H - b + t • a = H - (b - t • a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg H, neg_sub, sub_eq_add_neg, add_comm (t • a),
      add_assoc]
  rw [he]
  exact hmin ht

/-- At an inactive constraint only the direction increasing compensation
is needed. A strictly positive coordinate permits both directions. -/
theorem optimum_of_min (hb : b ∈ cone F)
    (hmin : IsMinOn (fun x => P K (H - x)) (cone F) b) : Optimum K H F b := by
  have hnon (i : V) (hi : i ∈ F) : mean K (H - b) i ≤ 0 := by
    have h := variation hmin (fieldAt i (-1)) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      constructor
      · intro j
        by_cases hj : j = i
        · simpa [fieldAt, hj] using add_nonneg (show 0 ≤ b i from hb.1 i) ht'.le
        simpa [fieldAt, hj] using hb.1 j
      · intro j hj
        have he : j ≠ i := fun e => hj (e.symm ▸ hi)
        simp [fieldAt, he, hb.2 j hj])
    simpa [fieldAt, ite_mul] using h
  refine ⟨hb, hnon, ?_⟩
  intro i hpos
  have hi : i ∈ F := by
    by_contra hn
    exact hpos.ne' (hb.2 i hn)
  have h := variation hmin (fieldAt i 1) (by
    filter_upwards [Ioo_mem_nhdsGT hpos] with t ht
    constructor
    · intro j
      by_cases hj : j = i
      · simpa [fieldAt, hj] using ht.2.le
      simpa [fieldAt, hj] using hb.1 j
    · intro j hj
      have he : j ≠ i := fun e => hj (e.symm ▸ hi)
      simp [fieldAt, he, hb.2 j hj])
  exact le_antisymm (hnon i hi) (by simpa [fieldAt, ite_mul] using h)

/-- Strict minimality over the entire nonnegative cone. -/
theorem Optimum.strict (ho : Optimum K H F b) (hc : c ∈ cone F) (hne : b ≠ c) :
    P K (H - b) < P K (H - c) := by
  have hlt := tangent_lt K (H - b) (H - c) (by
    intro e
    exact hne (sub_right_injective e))
  refine lt_of_le_of_lt (le_add_of_nonneg_right ?_) hlt
  apply Finset.sum_nonneg
  intro i _
  have hcm : c i * mean K (H - b) i ≤ 0 := by
    by_cases hi : i ∈ F
    · exact mul_nonpos_of_nonneg_of_nonpos (hc.1 i) (ho.nonpos i hi)
    simp [hc.2 i hi]
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_cancel_left, sub_mul, ho.product]
  exact sub_nonneg.mpr hcm

theorem Optimum.isMinOn (ho : Optimum K H F b) :
    IsMinOn (fun x => P K (H - x)) (cone F) b := by
  intro c hc
  rcases eq_or_ne b c with h | h
  · exact le_of_eq (congrArg (fun x => P K (H - x)) h)
  exact (ho.strict hc h).le

/-- Comparing opposite background shifts by the total source bounds
the magnetization of an active compensating site. -/
theorem Optimum.active_bound (ho : Optimum K H F b)
    (hK : ∀ i j, 0 ≤ K i j) (hH : 0 ≤ H) (i : V) (hi : 0 < b i) :
    mean K b i ≤ 2 * mean K H i := by
  have he : b - H = -(H - b) := (neg_sub _ _).symm
  have h := influence K hK b H hH i
  rw [he, mean_neg, ho.active i hi, mean_neg] at h
  have hm := mean_mono K hK b (b + H) (le_add_of_nonneg_right hH) i
  linarith

/-- The pressure saved by compensation is bounded at the unperturbed
field, with no field derivative at the optimum in the conclusion. -/
theorem pressure_cost (K : V → V → ℝ) (H b : V → ℝ) :
    P K H - P K (H - b) ≤ ∑ i, b i * mean K H i := by
  have h := tangent K H (H - b)
  simp only [Pi.sub_apply, sub_sub_cancel_left, neg_mul, Finset.sum_neg_distrib] at h
  linarith

end IsingI.Barrier
