module

public import UniqueCFT.Conformal.Domain.Physical

/-! A heat tail for one vector. At a fixed positive imaginary time it
gives a graph estimate on all members of a bounded local family. For
a smooth limiting vector the estimates are uniform down to time zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {M : ModularAction E}

def HeatTail (P : Resolution M) (S : Heat U) (x : E) (B c : ℝ) : Prop :=
  ∀ n : ℕ, ∀ t ∈ Ioc (0 : ℝ) 1,
    ‖P.high n (S.T t x)‖ ≤ 2 * B * Real.exp (-(c * t^3 * 16^n))

variable {P : Resolution M} {S : Heat U} {x : E} {B c t : ℝ}

theorem Heat.difference_heat (S : Heat U) (ht : 0 ≤ t) {s : ℝ} (hs : 0 ≤ s)
    (j : ℕ) (x : E) : S.difference s j (S.T t x) = S.T t (S.difference s j x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Heat.difference_succ, Heat.difference_succ, ih, map_sub,
      ← S.add s t hs ht, ← S.add t s ht hs, add_comm s t]

theorem Heat.tendsto_zero (S : Heat U) (hx : x ∈ U.generatorDomain) :
    Tendsto (fun t => S.T t x) (𝓝[>] 0) (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := ht.mul_const ‖energy U x‖
  rw [zero_mul] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [norm_sub_rev]
  exact S.sub_le ht.le hx

namespace HeatTail

theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {v : ι → E}
    (hv : Tendsto v l (𝓝 x)) (ht : ∀ᶠ j in l, HeatTail P S (v j) B c) :
    HeatTail P S x B c := by
  intro n s hs
  have hc : Continuous (fun y => P.high n (S.T s y)) :=
    (P.high n).continuous.comp (S.T s).continuous
  exact le_of_tendsto ((hc.tendsto x).comp hv).norm (ht.mono fun _ h => h n s hs)

theorem fixed (ht : HeatTail P S x B c) (hB : 0 ≤ B) (hc : 0 < c)
    (hs : t ∈ Ioc (0 : ℝ) 1) :
    P.Tail (2 * B * heatCost (c * t^3)) (S.T t x) := by
  intro n
  have hw := heatWidth_pos n
  have hw' : heatWidth n ≤ 1 := by simpa using heat_sample_le (by decide : 1 ≤ 5) n
  have hc' := mul_pos hc (pow_pos hs.1 3)
  have he := heat_exp_le hc' (by decide : 0 < 1) n
  rw [Nat.cast_one, one_mul] at he
  refine (ht n t hs).trans ?_
  rw [mul_assoc (2 * B) (heatCost (c * t^3))]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ he) (by positivity)
  rw [Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hc'.le (pow_le_one₀ hw.le hw')) (by positivity)

private theorem sample (ht : HeatTail P S x B c) (hB : 0 ≤ B) (hc : 0 < c)
    (hs : t ∈ Ioc (0 : ℝ) (1 / 2)) (n : ℕ) (hn : 0 < n)
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ 5) :
    ‖P.high n (S.T (k * heatWidth n) (S.T t x))‖ ≤
      2 * B * (heatCost c * (1 / 32 : ℝ)^n) := by
  have hw : 0 < (k : ℝ) * heatWidth n := mul_pos (by positivity) (heatWidth_pos n)
  have hw' : k * heatWidth n ≤ 1 / 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h := heat_sample_le hk' m
    rw [heatWidth, pow_succ]
    unfold heatWidth at h
    linarith only [h]
  have hu : k * heatWidth n + t ∈ Ioc (0 : ℝ) 1 :=
    ⟨add_pos hw hs.1, by linarith only [hw', hs.2]⟩
  rw [← S.add _ _ hw.le hs.1.le]
  refine (ht _ _ hu).trans (mul_le_mul_of_nonneg_left (le_trans ?_ (heat_exp_le hc hk n))
    (by positivity))
  rw [Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hw.le (le_add_of_nonneg_right hs.1.le) 3) hc.le) (by positivity)

theorem uniform (ht : HeatTail P S x B c) (hx : SmoothVector U x)
    (hB : 0 ≤ B) (hc : 0 < c) (hs : t ∈ Ioc (0 : ℝ) (1/2)) :
    P.Tail (‖x‖ + (62 * B * heatCost c + ‖(velocity U)^[5] x‖)) (S.T t x) := by
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · have hcost : 0 ≤ heatCost c := by unfold heatCost; positivity
    rw [pow_zero, mul_one]
    exact (P.contract 0 _).trans ((S.contract _ hs.1.le _).trans (le_add_of_nonneg_right
      (by positivity)))
  · have hu := heatWidth_pos n
    refine (S.norm_test_le (P.high n) hu.le 5
      (fun _ hk hk' => ht.sample hB hc hs n hn hk hk')).trans ?_
    rw [S.difference_heat hs.1.le hu.le]
    have hd := (P.contract n _).trans ((S.contract t hs.1.le _).trans
      (hx.norm_difference S hu.le 5))
    have he := hd.trans (mul_le_mul_of_nonneg_right (heatWidth_fifth n) (norm_nonneg _))
    refine (add_le_add_right he _).trans ?_
    rw [add_mul]
    refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
    ring

end HeatTail
end UniqueCFT.Diamond.Domain
end
