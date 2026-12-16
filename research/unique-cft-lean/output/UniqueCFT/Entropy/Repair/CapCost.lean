module

public import UniqueCFT.Entropy.Repair.CapFrame

/-! Average an absolute pressure replacement over the cap sector. The
comparison window is fixed in the contact frame. No smoothness of
the two conditional pressures is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Sweep Set Real Filter MeasureTheory

variable {S : Finset Site → ℝ} {M β N R r : ℝ} {A : Set ℂ} {B : ℝ → Set ℂ} {f : ℝ → ℝ}

theorem measurable_readAt (S : Finset Site → ℝ) (ha : MeasurableSet A) (s β : ℝ) :
    Measurable (readAt S A s β) := by
  have he : Continuous (Shoulder.rise s) := by unfold Shoulder.rise; fun_prop
  have hz : Measurable (fun t => -Shoulder.point s β (Shoulder.rise s t)) :=
    (Shoulder.measurable_point measurable_const measurable_const he.measurable).neg
  exact TwoSided.measurable_pressure S (K := fun _ : ℝ => A) (measurable_snd ha) hz

/-- A cap-side reading in the common planar frame. -/
def CapSide (S : Finset Site → ℝ) (N R r β : ℝ) (B : ℝ → Set ℂ) (f : ℝ → ℝ) : Prop :=
  ∀ ψ ∈ Icc (3*angleWidth) (4*angleWidth), ∀ φ ∈ Icc (0 : ℝ) β,
    readAt S (B ψ) (N*r) β φ = ArcLoop.angular S (N*R+N*r) (N*r) ψ (f φ)

theorem CapSide.integrable (h : CapSide S N R r β B f) (hm : SiteBound S M)
    (hb : 0 ≤ β) (ha : MeasurableSet A) (hf : Measurable f) :
    IntervalIntegrable (fun ψ => mismatch S (B ψ) A N r β)
      volume (3*angleWidth) (4*angleWidth) := by
  let X := fun ψ φ => |ArcLoop.angular S (N*R+N*r) (N*r) ψ (f φ) - readAt S A (N*r) β φ|
  have hx : Measurable (Function.uncurry X) :=
    continuous_abs.measurable.comp (((ArcLoop.measurable_angular S _ _).comp
      (measurable_fst.prodMk (hf.comp measurable_snd))).sub
      ((measurable_readAt S ha (N*r) β).comp measurable_snd))
  have hu (ψ φ : ℝ) : |X ψ φ| ≤ M + M := by
    unfold X
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (ArcLoop.angular_bound hm _ _ _ _)
      (TwoSided.pressure_bound hm _ _))
  have hi := (ArcLoop.rectangle_integrable hx hu (div_nonneg hb two_pos.le)).const_mul (N^2*r)
  apply hi.congr
  rw [uIoc_of_le (by linarith [angleWidth_pos] : 3*angleWidth ≤ 4*angleWidth)]
  intro ψ hψ
  simp only [mismatch, intervalIntegral.integral_of_le (div_nonneg hb two_pos.le)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro φ hφ
  simp only [X, h ψ (Ioc_subset_Icc_self hψ) φ ⟨hφ.1.le, hφ.2.trans (half_le_self hb)⟩]

theorem CapSide.read (h : CapSide S N R r β B f) (hb : 0 ≤ β)
    {ψ : ℝ} (hψ : ψ ∈ Icc (3*angleWidth) (4*angleWidth)) :
    (∫ φ in Ioc (0 : ℝ) (β/2), ArcLoop.capSample S N R r f ψ φ) =
      reading S (B ψ) N r β sin := by
  rw [reading, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro φ hφ
  simp only [ArcLoop.capSample, h ψ hψ φ ⟨hφ.1.le, hφ.2.trans (half_le_self hb)⟩]
  ring

theorem average_bound {G H : ℝ → ℝ} (c : ℝ)
    (hi : IntervalIntegrable H volume (3*angleWidth) (4*angleWidth))
    (hb : ∀ ψ ∈ Icc (3*angleWidth) (4*angleWidth), |G ψ| ≤ c * H ψ) :
    |angleAverage G| ≤ c * angleAverage H := by
  have ha : 3*angleWidth ≤ 4*angleWidth := by linarith [angleWidth_pos]
  rw [angleAverage, angleAverage, abs_mul, abs_of_pos (inv_pos.mpr angleWidth_pos),
    mul_left_comm c, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_of_le ha]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr angleWidth_pos.le)
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hi.1.const_mul c)
    ((ae_restrict_mem measurableSet_Ioc).mono fun ψ hψ => by
      simpa only [Real.norm_eq_abs] using hb ψ (Ioc_subset_Icc_self hψ))

theorem CapSide.bound (h : CapSide S N R r β B f) (hm : SiteBound S M)
    (hb : 0 ≤ β) (hr : 0 ≤ r) (ha : MeasurableSet A) (hf : Measurable f)
    (hB : ∀ ψ, MeasurableSet (B ψ)) :
    |angleAverage (fun ψ => (∫ φ in Ioc (0 : ℝ) (β/2), ArcLoop.capSample S N R r f ψ φ) -
      reading S A N r β sin)| ≤
    β/2 * angleAverage (fun ψ => mismatch S (B ψ) A N r β) := by
  apply average_bound _ (h.integrable hm hb ha hf)
  intro ψ hψ
  simp only [h.read hb hψ]
  exact mismatch_bound hm (hB ψ) ha N hr measurable_sin abs_sin_le_one
    (fun t ht => abs_sin_le_abs.trans ((abs_of_pos ht.1).trans_le ht.2))

end UniqueCFT.Entropy.Repair
end
