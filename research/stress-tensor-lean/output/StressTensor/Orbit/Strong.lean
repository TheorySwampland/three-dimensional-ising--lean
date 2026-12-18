module

public import StressTensor.Orbit.Budget

/-! Upgrading convergence in probability to mean square convergence
for observables whose fourth moments are bounded on a common tail. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {g : Ω → ℝ}

theorem BoundedMean.add (hx : BoundedMean P X) (hy : BoundedMean P Y) :
    BoundedMean P (fun n ω => X n ω + Y n ω) := by
  obtain ⟨B,hB⟩ := hx
  obtain ⟨C,hC⟩ := hy
  refine ⟨B+C,?_⟩
  filter_upwards [hB,hC] with n hn hm
  refine ⟨hn.1.add hm.1,?_⟩
  rw [integral_add hn.1 hm.1]
  exact add_le_add hn.2 hm.2

theorem BoundedMean.const (hg : Integrable g P) : BoundedMean P (fun _ => g) :=
  ⟨∫ ω, g ω ∂P,Eventually.of_forall fun _ => ⟨hg,le_rfl⟩⟩

theorem fourth_identity (x : ℝ) : |x|^4 = (x^2)^2 := by
  rw [show (4 : ℕ) = 2*2 from rfl,pow_mul,sq_abs]

theorem BoundedMean.fourth_sub
    (hx : BoundedMean P (fun n ω => |X n ω|^4)) (hm : ∀ n, Measurable (X n))
    (hg : Measurable g) (hi : Integrable (fun ω => |g ω|^4) P) :
    BoundedMean P (fun n ω => ((X n ω - g ω)^2)^2) := by
  refine ((hx.add (.const hi)).scale (2^4) (by norm_num)).mono
    (fun n => (((hm n).sub hg).pow_const 2).pow_const 2) (fun _ _ => sq_nonneg _) ?_
  intro n ω
  rw [← fourth_identity]
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,abs_neg,
    Fintype.card_fin,show (↑(Nat.succ (Nat.succ 0)) : ℝ) = 2 by norm_num,sub_eq_add_neg] using
    sum_power_le ![X n ω,-g ω] 4

variable [IsFiniteMeasure P]

theorem zero_error (hm : ∀ n, Measurable (X n)) (hg : Measurable g)
    (ht : TendstoInMeasure P X atTop g) :
    TendstoInMeasure P (fun n ω => (X n ω - g ω)^2) atTop (fun _ => 0) := by
  refine (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (((hm n).sub hg).pow_const 2).aestronglyMeasurable)).mpr ?_
  intro s hs
  obtain ⟨v,hv,hl⟩ := (ht.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨v,hv,?_⟩
  filter_upwards [hl] with ω hω
  simpa only [Pi.sub_apply,Function.comp_apply,sub_self,zero_pow (by decide : 2 ≠ 0)] using
    (hω.sub_const (g ω)).pow 2

theorem fourth_to_strong (hm : ∀ n, Measurable (X n))
    (ht : TendstoInMeasure P X atTop g)
    (hb : BoundedMean P (fun n ω => |X n ω|^4)) :
    MemLp g 2 P ∧ (∀ᶠ n in atTop, MemLp (X n) 2 P) ∧
      Tendsto (fun n => ∫ ω, (X n ω - g ω)^2 ∂P) atTop (𝓝 0) := by
  have hg := ht.aemeasurable (fun n => (hm n).aemeasurable)
  have hs := Route.tendstoInMeasure_pow hm (ht.congr_right hg.ae_eq_mk) 2
  have hc := hb
  simp only [fourth_identity] at hc
  obtain ⟨_,hc⟩ := hc
  obtain ⟨hi,_,_⟩ := Route.l1_limit_of_eventual_square_bound
    (fun n => (hm n).pow_const 2) hs hc
  have hi' : Integrable (fun ω => |hg.mk g ω|^4) P := by
    simp only [fourth_identity]
    exact hi.integrable_sq
  have hj := hb.fourth_sub hm hg.measurable_mk hi'
  obtain ⟨_,hj⟩ := hj
  obtain ⟨_,_,hl⟩ := Route.l1_limit_of_eventual_square_bound
    (fun n => (((hm n).sub hg.measurable_mk).pow_const 2))
    (zero_error hm hg.measurable_mk (ht.congr_right hg.ae_eq_mk)) hj
  refine ⟨?_,?_,?_⟩
  · refine MemLp.ae_eq hg.ae_eq_mk.symm ?_
    exact (memLp_two_iff_integrable_sq hg.measurable_mk.aestronglyMeasurable).mpr
      (hi.integrable (by norm_num))
  · filter_upwards [hc] with n hn
    exact (memLp_two_iff_integrable_sq (hm n).aestronglyMeasurable).mpr
      (((memLp_two_iff_integrable_sq ((hm n).pow_const 2).aestronglyMeasurable).mpr hn.1).integrable
        (by norm_num))
  refine hl.congr fun n => integral_congr_ae ?_
  filter_upwards [hg.ae_eq_mk] with ω he
  simp only [Pi.sub_apply,sub_zero,abs_of_nonneg (sq_nonneg (_ : ℝ)),he]

theorem BoundedMean.product_fourth {I : Type*} [Fintype I] {F : I → ℕ → Ω → ℝ}
    {k : ℕ} (hm : ∀ i n, Measurable (F i n))
    (hb : ∀ i, BoundedMean P (fun n ω => |F i n ω| ^ (2*k)))
    (hk : Fintype.card I * 2 ≤ k) :
    BoundedMean P (fun n ω => |∏ i, F i n ω|^4) := by
  have hi (i) : BoundedMean P (fun n ω => |F i n ω ^ 2| ^ k) := by
    simpa only [pow_mul,abs_pow] using hb i
  have hj := BoundedMean.product_square (fun i n => (hm i n).pow_const 2) hi hk
  simpa only [fourth_identity,Finset.prod_pow] using hj

end StressTensor.Orbit
end
