module

public import UniqueCFT.Analysis.Rigidity.Straighten
public import UniqueCFT.Analysis.Rigidity.RadialCase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two families of straight segments suffice in a coordinate system
adapted to the residual. One contracts the whole chart and the other
lands on the fixed set. The exponents in different transverse
directions need not agree. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ}

structure NormalSegments (f : E → E) where
  P : E →L[ℝ] E
  α : ℝ
  exponent : α ∈ Ioc (0:ℝ) 1
  D : ℝ
  one : 1 ≤ D
  travel : ∀ᶠ x in 𝓝 (0:E), f (x-P x) = 0 ∧ ‖P x‖ ≤ D*‖f x‖^α ∧
    ∀ t ∈ Icc (0:ℝ) 1, ‖f (t • x)‖ ≤ D*‖f x‖ ∧ ‖f (x-t • P x)‖ ≤ D*‖f x‖

theorem LocalContraction.segments {P : E → E} {v : E → ℝ} {D α : ℝ}
    (hD : 1 ≤ D) (hα : α ∈ Ioc (0:ℝ) 1)
    (hP : Tendsto P (𝓝 0) (𝓝 0))
    (h : ∀ᶠ x in 𝓝 (0:E), v (x-P x) = 0 ∧ ‖P x‖ ≤ D*(v x)^α ∧
      ∀ t ∈ Icc (0:ℝ) 1, v (t • x) ≤ D*v x ∧ v (x-t • P x) ≤ D*v x) :
    LocalContraction v := by
  intro r hr
  obtain ⟨s,hs,hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  let u := min s r
  have hu := lt_min hs hr
  let S := closedBall (0:E) u
  have hn : S ∈ 𝓝 (0:E) := closedBall_mem_nhds _ hu
  have hsub : S ⊆ closedBall (0:E) s := closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨S,hn,closedBall_subset_closedBall (min_le_right _ _),?_,
    D,zero_lt_one.trans_le hD,α,hα,?_⟩
  · refine ⟨⟨fun t x => t • x,D,hD,fun x _ => zero_smul _ _,fun x _ => one_smul _ _,
      ?_,?_,?_,?_⟩⟩
    · intro t ht x hx
      rw [show S = closedBall (0:E) u from rfl,mem_closedBall,dist_zero_right] at hx ⊢
      exact (TransverseOrder.norm_step ht x).trans hx
    · exact fun t ht x hx => ((hb (hsub hx)).2.2 t ht).1
    · intro x _ a _ b _
      rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm |a-b|]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) hD)
        (abs_nonneg _)
    · intro t ht x _ y _
      rw [← smul_sub]
      exact (TransverseOrder.norm_step ht _).trans (le_mul_of_one_le_left (norm_nonneg _) hD)
  have ht : Tendsto (fun x : E => x-P x) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,sub_zero] using
      ((tendsto_id (x := 𝓝 (0:E))).sub hP)
  have he : ∀ᶠ x in 𝓝 (0:E), x ∈ S := hn
  filter_upwards [h,he,ht.eventually he] with x hx hx₀ hx₁
  refine ⟨fun t => x-t • P x,by simp,by simp only [one_smul,hx.1],?_,?_⟩
  · intro t ht
    refine ⟨?_,(hx.2.2 t ht).2⟩
    have h := (convex_closedBall (0:E) u).add_smul_sub_mem hx₀ hx₁ ht
    simpa only [sub_right_comm x (P x) x,sub_self,zero_sub,smul_neg,← sub_eq_add_neg] using h
  intro a _ b _
  rw [sub_sub_sub_cancel_left,← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm,
    mul_comm |a-b|]
  exact mul_le_mul_of_nonneg_right hx.2.1 (abs_nonneg _)

theorem NormalSegments.localContraction (d : NormalSegments f) :
    LocalContraction (fun x => ‖f x‖) := by
  have ht : Tendsto d.P (𝓝 0) (𝓝 0) := by simpa only [map_zero] using d.P.continuous.tendsto 0
  refine LocalContraction.segments d.one d.exponent ht ?_
  filter_upwards [d.travel] with x hx
  exact ⟨by rw [hx.1,norm_zero],hx.2⟩

def TransverseOrder.segments (d : TransverseOrder f) : NormalSegments f where
  P := d.P
  α := (d.n:ℝ)⁻¹
  exponent := by
    have h₁ : (1:ℝ) ≤ d.n := by exact_mod_cast Nat.one_le_of_lt d.positive
    exact ⟨inv_pos.mpr (zero_lt_one.trans_le h₁),inv_le_one_of_one_le₀ h₁⟩
  D := max (d.D^2) (d.D^((d.n:ℝ)⁻¹))
  one := (one_le_pow₀ d.one).trans (le_max_left _ _)
  travel := by
    obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp d.compare
    have ht : Tendsto (fun x : E => x-d.P x) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq,map_zero,sub_zero] using
        ((tendsto_id (x := 𝓝 (0:E))).sub (d.P.continuous.tendsto 0))
    have he : ∀ᶠ x in 𝓝 (0:E), x ∈ closedBall (0:E) r := closedBall_mem_nhds _ hr
    filter_upwards [he,ht.eventually he] with x hx hy
    refine ⟨?_,(d.power x (hb hx).1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),?_⟩
    · have hz := (hb hy).2
      rw [map_sub,d.proj,sub_self,norm_zero,zero_pow d.positive.ne',mul_zero] at hz
      exact norm_le_zero_iff.mp hz
    intro t ht
    have hc {y : E} (hy : y ∈ closedBall (0:E) r) (h : ‖d.P y‖ ≤ ‖d.P x‖) :
        ‖f y‖ ≤ max (d.D^2) (d.D^((d.n:ℝ)⁻¹))*‖f x‖ :=
      (d.control (hb hx).1 (hb hy).2 h).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    constructor
    · refine hc ?_ (by rw [map_smul]; exact TransverseOrder.norm_step ht _)
      rw [mem_closedBall,dist_zero_right] at hx ⊢
      exact (TransverseOrder.norm_step ht _).trans hx
    · apply hc
      · have h := (convex_closedBall (0:E) r).add_smul_sub_mem hx hy ht
        simpa only [sub_right_comm x (d.P x) x,sub_self,zero_sub,smul_neg,← sub_eq_add_neg] using h
      · rw [map_sub,map_smul,d.proj,show d.P x - t • d.P x = (1-t) • d.P x by rw [sub_smul,one_smul]]
        exact TransverseOrder.norm_step (show 1-t ∈ Icc (0:ℝ) 1 from
          ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩) _

theorem Relative.hasCenter_in_chart [ProperSpace E] (h : Relative G f)
    (hF : Straightens F) (d : NormalSegments (f ∘ F)) : Nonempty (Center f) :=
  h.hasCenter_of_passage (d.localContraction.transport (v := fun x => ‖f x‖) (F := F) (fun x => norm_nonneg (f x)) hF)

end UniqueCFT.Rigidity
end
