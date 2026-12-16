module

public import UniqueCFT.Analysis.Rigidity.Newton.OuterMajorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Outside the balancing window the leading term absorbs the
entire lower polynomial. The upper estimate holds on both sides
of the balancing threshold. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Data.Scale

open Set Metric Filter Hadamard
open scoped Topology

variable {m : ℕ}

private theorem absorb {M C L B v u A T : ℝ} (hL : 0 < L) (hB : 0 ≤ B)
    (hM : 1 ≤ M) (hl : 4*B ≤ M*L) (hu : B+(L+1) ≤ C) (hc : 4 ≤ C*L)
    (hv : 0 ≤ v) (ha : |A| ≤ B*(v*(max |u| v)^m))
    (ht : L/2 ≤ |T|) (ht' : |T| ≤ L+1) :
    |A+u^(m+1)*T| ≤ C*(max |u| v)^(m+1) ∧
    (M*v ≤ |u| → |u|^(m+1) ≤ C*|A+u^(m+1)*T|) := by
  have hp := (abs_nonneg u).trans (le_max_left _ v)
  constructor
  · have he : |A| ≤ B*(max |u| v)^(m+1) := by
      rw [pow_succ']
      exact ha.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hp _)) hB)
    have hf : |u^(m+1)*T| ≤ (L+1)*(max |u| v)^(m+1) := by
      rw [abs_mul,abs_pow,mul_comm]
      exact mul_le_mul ht' (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _)
        (pow_nonneg (abs_nonneg _) _) (by positivity)
    refine (abs_add_le _ _).trans ?_
    linarith only [he,hf,mul_le_mul_of_nonneg_right hu (pow_nonneg hp (m+1))]
  intro h
  rw [max_eq_left ((le_mul_of_one_le_left hv hM).trans h)] at ha
  have hb : 4*B*v ≤ L*|u| := by
    linarith only [mul_le_mul_of_nonneg_right hl hv,mul_le_mul_of_nonneg_left h hL.le]
  have hq : 4*|A| ≤ L*|u|^(m+1) := by
    rw [pow_succ]
    linarith only [ha,mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg u) m)]
  have hi := abs_sub (A+u^(m+1)*T) A
  rw [add_sub_cancel_left,abs_mul,abs_pow] at hi
  have hj : L*|u|^(m+1) ≤ 4*|A+u^(m+1)*T| := by
    linarith only [hq,hi,mul_le_mul_of_nonneg_left ht (pow_nonneg (abs_nonneg u) (m+1))]
  apply le_of_mul_le_mul_left _ hL
  linarith only [hj,mul_le_mul_of_nonneg_right hc (abs_nonneg (A+u^(m+1)*T))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (E × ℝ) × ℝ → ℝ} {a : E} {d : Data f a m}

theorem outer (s : d.Scale) : ∃ M ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∃ δ > (0:ℝ),
    ∀ y ∈ ball a δ, ∀ t ∈ Ioc (0:ℝ) δ, ∀ u : ℝ, |u| ≤ δ →
      |f ((y,t^s.p),u)| ≤ C*(max |u| (t^s.q))^(m+1) ∧
      (M*t^s.q ≤ |u| → |u|^(m+1) ≤ C*|f ((y,t^s.p),u)|) := by
  let B := ∑ j ∈ d.indices, (|d.c j (a,0)|+1)
  let L := |coeff f (m+1) (a,0)|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) zero_le_one
  have hL : 0 < L := abs_pos.mpr d.centered.leading
  obtain ⟨ρ,hρ,hd⟩ := outer_data d
  let δ := min 1 (ρ/2)
  let M := max 1 (4*B/L)
  let C := max (B+(L+1)) (4/L)
  have hM : 1 ≤ M := le_max_left _ _
  have hC : B+(L+1) ≤ C := le_max_left _ _
  have hδ : 0 < δ := lt_min one_pos (half_pos hρ)
  have hδ' : δ < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  refine ⟨M,hM,C,by linarith only [hB,hL,hC],δ,hδ,?_⟩
  intro y hy t ht u hu
  have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have he : ((y,t^s.p),u) ∈ ball ((a,(0:ℝ)),(0:ℝ)) ρ := by
    rw [← ball_prod_same,← ball_prod_same]
    refine ⟨⟨ball_subset_ball hδ'.le hy,?_⟩,?_⟩
    · rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht.1.le _)]
      exact (pow_le_of_le_one ht.1.le ht'.2 s.p_pos.ne').trans_lt (ht.2.trans_lt hδ')
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact hu.trans_lt hδ'
  obtain ⟨hh,hl,hu',hc⟩ := hd _ he
  rw [hh]
  exact absorb hL hB hM ((div_le_iff₀ hL).mp (le_max_right _ _)) hC
    ((div_le_iff₀ hL).mp (le_max_right _ _)) (pow_nonneg ht.1.le _) (s.lower_sum ht' u y hc)
      hl hu'

end UniqueCFT.Rigidity.Newton.Data.Scale
end
