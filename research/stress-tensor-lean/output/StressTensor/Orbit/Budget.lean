module

public import StressTensor.Route.Polynomial.Regular.Pairing

/-! High moments of each observable control the square of any finite
product. Their dependence is arbitrary, including identical windows. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : ℕ → Ω → ℝ} {F : I → ℕ → Ω → ℝ} {k : ℕ}

def BoundedMean (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, Integrable (X n) P ∧ (∫ ω, X n ω ∂P) ≤ C

omit [IsFiniteMeasure P] in
theorem BoundedMean.mono (hy : BoundedMean P Y)
    (hm : ∀ n, Measurable (X n)) (hn : ∀ n ω, 0 ≤ X n ω)
    (hle : ∀ n ω, X n ω ≤ Y n ω) : BoundedMean P X := by
  obtain ⟨C,hC⟩ := hy
  refine ⟨C,?_⟩
  filter_upwards [hC] with n hi
  have hj : Integrable (X n) P := by
    refine hi.1.mono' (hm n).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hn _ _)]
    exact hle _ _
  exact ⟨hj,(integral_mono hj hi.1 (hle n)).trans hi.2⟩

omit [IsFiniteMeasure P] in
theorem BoundedMean.scale (hy : BoundedMean P Y) (k : ℝ) (hk : 0 ≤ k) :
    BoundedMean P (fun n ω => k * Y n ω) := by
  obtain ⟨C,hC⟩ := hy
  refine ⟨k*C,?_⟩
  filter_upwards [hC] with n hi
  refine ⟨hi.1.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hi.2 hk

theorem BoundedMean.add_one (hy : BoundedMean P Y) :
    BoundedMean P (fun n ω => 1 + Y n ω) := by
  obtain ⟨C,hC⟩ := hy
  refine ⟨(∫ _ : Ω, (1 : ℝ) ∂P) + C,?_⟩
  filter_upwards [hC] with n hi
  refine ⟨(integrable_const _).add hi.1,?_⟩
  rw [integral_add (integrable_const _) hi.1]
  exact add_le_add le_rfl hi.2

variable [Fintype I]

omit [IsFiniteMeasure P] in
theorem BoundedMean.sum (hb : ∀ i, BoundedMean P (F i)) :
    BoundedMean P (fun n ω => ∑ i, F i n ω) := by
  unfold BoundedMean at hb
  choose C hC using hb
  refine ⟨∑ i, C i,?_⟩
  filter_upwards [eventually_all.mpr hC] with n hn
  have hi := fun i (_ : i ∈ Finset.univ) => (hn i).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_le_sum fun i _ => (hn i).2

theorem sum_power_le [Nonempty I] (f : I → ℝ) (k : ℕ) :
    |∑ i, f i| ^ k ≤ (Fintype.card I : ℝ)^k * ∑ i, |f i|^k := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image Finset.univ (fun i => |f i|) Finset.univ_nonempty
  have he := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum hm)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  refine (pow_le_pow_left₀ (abs_nonneg _) he k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => |f i|^k)
    (fun _ _ => by positivity) hj) (by positivity)

theorem product_power_le (f : I → ℝ) (hk : Fintype.card I * 2 ≤ k) :
    (∏ i, f i)^2 ≤ 1 + ∑ i, |f i|^k := by
  cases isEmpty_or_nonempty I with
  | inl he => simp
  | inr he =>
    obtain ⟨j,hj,hm⟩ := Finset.exists_max_image Finset.univ (fun i => |f i|) Finset.univ_nonempty
    have hp := Finset.prod_le_prod₀ (fun i _ => abs_nonneg (f i)) hm
    rw [Finset.prod_const,Finset.card_univ] at hp
    rw [← sq_abs,Finset.abs_prod]
    refine (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hp 2).trans ?_
    rw [← pow_mul]
    rcases le_total |f j| 1 with h|h
    · exact (pow_le_one₀ (abs_nonneg _) h).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))
    exact (pow_le_pow_right₀ h hk).trans (le_add_of_nonneg_of_le one_pos.le
      (Finset.single_le_sum (f := fun i => |f i|^k) (fun _ _ => by positivity) hj))

omit [IsFiniteMeasure P] in
theorem BoundedMean.sum_power [Nonempty I] (hm : ∀ i n, Measurable (F i n))
    (hb : ∀ i, BoundedMean P (fun n ω => |F i n ω| ^ k)) :
    BoundedMean P (fun n ω => |∑ i, F i n ω| ^ k) := by
  refine ((BoundedMean.sum hb).scale ((Fintype.card I : ℝ)^k) (by positivity)).mono
    (fun n => (continuous_abs.measurable.comp (Finset.measurable_sum _ (fun i _ => hm i n))).pow_const k)
    (fun _ _ => by positivity) ?_
  exact fun n ω => sum_power_le (fun i => F i n ω) k

theorem BoundedMean.product_square (hm : ∀ i n, Measurable (F i n))
    (hb : ∀ i, BoundedMean P (fun n ω => |F i n ω| ^ k)) (hk : Fintype.card I * 2 ≤ k) :
    BoundedMean P (fun n ω => (∏ i, F i n ω)^2) := by
  refine (BoundedMean.sum hb).add_one.mono
    (fun n => (Finset.measurable_prod _ (fun i _ => hm i n)).pow_const 2)
    (fun _ _ => sq_nonneg _) ?_
  exact fun n ω => product_power_le (fun i => F i n ω) hk

end StressTensor.Orbit
end
