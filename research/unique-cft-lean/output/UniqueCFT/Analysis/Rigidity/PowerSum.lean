module

public import UniqueCFT.Analysis.Rigidity.NormalSegments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A residual comparable with a sum of powers in separate transverse
directions. Both radial contractions and short passages are obtained
by multiplication by scalars between zero and one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric Finset
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure PowerSum (ι : Type*) [Fintype ι] (f : E → E) where
  P : ι → E →L[ℝ] E
  proj : ∀ i x, P i ((∑ j, P j) x) = P i x
  n : ι → ℕ
  positive : ∀ i, 0 < n i
  D : ℝ
  one : 1 ≤ D
  compare : ∀ᶠ x in 𝓝 (0:E),
    (∑ i, ‖P i x‖^(n i)) ≤ D*‖f x‖ ∧ ‖f x‖ ≤ D*(∑ i, ‖P i x‖^(n i))

variable {ι : Type*} [Fintype ι] {F f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ}

namespace PowerSum

variable (d : PowerSum ι f)

def N := univ.sup d.n + 1

theorem pos : 0 < d.D := zero_lt_one.trans_le d.one

theorem exponent : (d.N:ℝ)⁻¹ ∈ Ioc (0:ℝ) 1 := by
  have hn : (1:ℝ) ≤ d.N := by unfold N; exact_mod_cast Nat.one_le_of_lt (Nat.succ_pos _)
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hn),inv_le_one_of_one_le₀ hn⟩

theorem distance (x : E) (hx : (∑ i, ‖d.P i x‖^(d.n i)) ≤ d.D*‖f x‖)
    (hsmall : d.D*‖f x‖ ≤ 1) :
    ‖(∑ i, d.P i) x‖ ≤ Fintype.card ι*(d.D^((d.N:ℝ)⁻¹))*‖f x‖^((d.N:ℝ)⁻¹) := by
  rw [_root_.sum_apply]
  have hd := d.pos
  have hl (i : ι) : ‖d.P i x‖ ≤ (d.D*‖f x‖)^((d.N:ℝ)⁻¹) := by
    have h₁ : ‖d.P i x‖^(d.n i) ≤ d.D*‖f x‖ :=
      (single_le_sum (f := fun j => ‖d.P j x‖^(d.n j)) (fun j _ => by positivity)
        (mem_univ i)).trans hx
    have h₂ : (d.n i:ℝ) ≤ d.N := by
      exact_mod_cast (le_sup (f := d.n) (mem_univ i)).trans (Nat.le_succ _)
    have hn := d.positive i
    exact (Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne').symm.le.trans
      ((Real.rpow_le_rpow (by positivity) h₁ (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_ge' (by positivity) hsmall d.exponent.1.le
          (inv_anti₀ (by positivity) h₂)))
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun i _ => hl i)).trans_eq ?_)
  rw [card_univ,nsmul_eq_mul,Real.mul_rpow hd.le (norm_nonneg _),mul_assoc]

def segments (hf : ContinuousAt f 0) (hz : f 0 = 0) : NormalSegments f where
  P := ∑ i, d.P i
  α := (d.N:ℝ)⁻¹
  exponent := d.exponent
  D := max (d.D^2) (Fintype.card ι*(d.D^((d.N:ℝ)⁻¹)))
  one := (one_le_pow₀ d.one).trans (le_max_left _ _)
  travel := by
    let Q := ∑ i, d.P i
    obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp d.compare
    have ht : Tendsto (fun x : E => x-Q x) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq,map_zero,sub_zero] using
        ((tendsto_id (x := 𝓝 (0:E))).sub (Q.continuous.tendsto 0))
    have he : ∀ᶠ x in 𝓝 (0:E), x ∈ closedBall (0:E) r := closedBall_mem_nhds _ hr
    have hc : ContinuousAt (fun x => d.D*‖f x‖) 0 := continuousAt_const.mul hf.norm
    have hm : ∀ᶠ x in 𝓝 (0:E), d.D*‖f x‖ < 1 :=
      hc.eventually (eventually_lt_nhds (show d.D*‖f 0‖ < 1 by simp [hz]))
    filter_upwards [he,ht.eventually he,hm] with x hx hy hm
    refine ⟨?_,(d.distance x (hb hx).1 hm.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),?_⟩
    · have h₁ := (hb hy).2
      have hi (i : ι) : ‖d.P i (x-Q x)‖^(d.n i) = 0 := by
        rw [map_sub,show d.P i (Q x) = d.P i x from d.proj i x,sub_self,norm_zero,
          zero_pow (d.positive i).ne']
      simp only [hi,sum_const_zero,mul_zero] at h₁
      exact norm_le_zero_iff.mp h₁
    intro t ht
    have hc {y : E} (hy : y ∈ closedBall (0:E) r) (h : ∀ i, ‖d.P i y‖ ≤ ‖d.P i x‖) :
        ‖f y‖ ≤ d.D^2*‖f x‖ := by
      have hl : (∑ i, ‖d.P i y‖^(d.n i)) ≤ d.D*‖f x‖ := (sum_le_sum
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) (d.n i))).trans (hb hx).1
      exact (hb hy).2.trans ((mul_le_mul_of_nonneg_left hl d.pos.le).trans_eq (by ring))
    have hup := mul_le_mul_of_nonneg_right
      (le_max_left (d.D^2) (Fintype.card ι*(d.D^((d.N:ℝ)⁻¹)))) (norm_nonneg (f x))
    constructor
    · refine le_trans (hc ?_ ?_) hup
      · rw [mem_closedBall,dist_zero_right] at hx ⊢
        exact (TransverseOrder.norm_step ht _).trans hx
      · intro i
        rw [map_smul]
        exact TransverseOrder.norm_step ht _
    · refine le_trans (hc ?_ ?_) hup
      · have h := (convex_closedBall (0:E) r).add_smul_sub_mem hx hy ht
        simpa only [sub_right_comm x (Q x) x,sub_self,zero_sub,smul_neg,← sub_eq_add_neg] using h
      · intro i
        rw [map_sub,map_smul,d.proj,show d.P i x-t • d.P i x = (1-t) • d.P i x by
          rw [sub_smul,one_smul]]
        exact TransverseOrder.norm_step (show 1-t ∈ Icc (0:ℝ) 1 from
          ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩) _

end PowerSum

theorem Relative.hasCenter_of_powerSum [ProperSpace E] (h : Relative G f)
    (hF : Straightens F) (d : PowerSum ι (f ∘ F)) : Nonempty (Center f) := by
  have ht : ContinuousAt F 0 := by
    rw [ContinuousAt,Tendsto,hF.onto,hF.zero]
  exact h.hasCenter_in_chart hF (d.segments
    ((hF.zero.symm ▸ h.regular.continuousAt : ContinuousAt f (F 0)).comp ht)
    (by rw [Function.comp_apply,hF.zero,h.vanishes]))

end UniqueCFT.Rigidity
end
