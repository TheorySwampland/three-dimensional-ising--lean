module

public import UniqueCFT.Observation.Entropy
public import UniqueCFT.Observation.Entropy.Moment
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring

/-! Whole-domain log moments from a fixed finite family of conditional
densities. Only a first inverse moment of each factor is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An absolute integer moment with its integrability witness. -/
structure AbsMomentBound (Γ : Measure Ω) (f : Ω → ℝ) (m : ℕ) (K : ℝ) : Prop where
  measurable : AEMeasurable f Γ
  integrable : Integrable (fun x => |f x| ^ m) Γ
  integral_le : (∫ x, |f x| ^ m ∂Γ) ≤ K

variable {Γ : Measure Ω} {f g : Ω → ℝ} {m : ℕ} {K K' : ℝ}

/-- The normalizing integral and one inverse moment give every fixed
integer moment of the log density. -/
theorem abs_log_pow_le {x : ℝ} (hx : 0 < x) (m : ℕ) :
    |Real.log x| ^ m ≤ (m.factorial : ℝ) * (x + x ^ (-1 : ℝ)) := by
  have he : Real.exp |Real.log x| ≤ x + x ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    rcases le_total 0 (Real.log x) with h | h
    · rw [abs_of_nonneg h, Real.exp_log hx]
      exact le_add_of_nonneg_right (inv_nonneg.mpr hx.le)
    · rw [abs_of_nonpos h, Real.exp_neg, Real.exp_log hx]
      exact le_add_of_nonneg_left hx.le
  rw [mul_comm, ← div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))]
  exact (Real.pow_div_factorial_le_exp _ (abs_nonneg _) m).trans he

namespace AbsMomentBound

theorem mono (h : AbsMomentBound Γ f m K) (hle : K ≤ K') : AbsMomentBound Γ f m K' :=
  ⟨h.measurable, h.integrable, h.integral_le.trans hle⟩

theorem congr (h : AbsMomentBound Γ f m K) (he : f =ᵐ[Γ] g) : AbsMomentBound Γ g m K := by
  have hp : (fun x => |f x| ^ m) =ᵐ[Γ] fun x => |g x| ^ m :=
    he.mono fun _ hx => congrArg (fun t => |t| ^ m) hx
  exact ⟨h.measurable.congr he, h.integrable.congr hp,
    (integral_congr_ae hp).symm.le.trans h.integral_le⟩

theorem comp {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {T : Y → Ω}
    (h : AbsMomentBound Γ f m K) (ht : MeasurePreserving T μ Γ) :
    AbsMomentBound μ (f ∘ T) m K := by
  refine ⟨h.measurable.comp_quasiMeasurePreserving ht.quasiMeasurePreserving,
    ht.integrable_comp_of_integrable h.integrable, ?_⟩
  have hm : AEStronglyMeasurable (fun x => |f x| ^ m) (μ.map T) :=
    ht.map_eq.symm ▸ h.integrable.aestronglyMeasurable
  have he := integral_map ht.aemeasurable hm
  rw [ht.map_eq] at he
  exact he.symm.le.trans h.integral_le

theorem log_of_inverse (hf : IsDensity Γ f) (hi : RpowBound Γ f (-1) K) (m : ℕ) :
    AbsMomentBound Γ (fun x => Real.log (f x)) m ((m.factorial : ℝ) * (1 + K)) := by
  have hm := hf.integrable.aemeasurable.log
  have hj := (hf.integrable.add hi.integrable).const_mul (m.factorial : ℝ)
  have hle : ∀ᵐ x ∂Γ, |Real.log (f x)| ^ m ≤
      (m.factorial : ℝ) * (f x + f x ^ (-1 : ℝ)) :=
    hf.positive.mono fun _ hx => abs_log_pow_le hx m
  have hk := hj.mono_nonneg ((continuous_abs.measurable.comp_aemeasurable hm).pow_const m).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) m) hle
  refine ⟨hm, hk, (integral_mono_ae hk hj hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hf.integrable hi.integrable, hf.integral_eq_one]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hi.integral_le 1) (Nat.cast_nonneg _)

/-- A fixed number of pieces suffices. No independence between pieces
or conditional densities is needed. -/
theorem sum {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ}
    (h : ∀ i ∈ s, AbsMomentBound Γ (X i) (m + 1) K) :
    AbsMomentBound Γ (fun x => ∑ i ∈ s, X i x) (m + 1) ((s.card : ℝ) ^ (m + 1) * K) := by
  have hm := Finset.aemeasurable_fun_sum s (fun i hi => (h i hi).measurable)
  have hi := (integrable_finsetSum s fun i hi => (h i hi).integrable).const_mul
    ((s.card : ℝ) ^ m)
  have hle (x : Ω) : |∑ i ∈ s, X i x| ^ (m + 1) ≤
      (s.card : ℝ) ^ m * ∑ i ∈ s, |X i x| ^ (m + 1) :=
    (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _).trans
      (pow_sum_le_card_mul_sum_pow (fun i _ => abs_nonneg (X i x)) m)
  have hj := hi.mono_nonneg ((continuous_abs.measurable.comp_aemeasurable hm).pow_const (m + 1)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) _) (Filter.Eventually.of_forall hle)
  refine ⟨hm, hj, (integral_mono hj hi hle).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i hi => (h i hi).integrable), pow_succ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := s) fun i hi => (h i hi).integral_le)

/-- Log moments of the full density, obtained by revealing finitely
many pieces in a fixed order. The maps can keep already revealed data.
Their joint independence is unnecessary. -/
theorem log_of_factors {ι : Type*} {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    (s : Finset ι) (m : ℕ) {ρ : ∀ i, Measure (Y i)} {T : ∀ i, Ω → Y i}
    {u : ∀ i, Y i → ℝ} (ht : ∀ i ∈ s, MeasurePreserving (T i) Γ (ρ i))
    (hu : ∀ i ∈ s, IsDensity (ρ i) (u i))
    (hi : ∀ i ∈ s, RpowBound (ρ i) (u i) (-1) K)
    (hf : ∀ᵐ x ∂Γ, f x = ∏ i ∈ s, u i (T i x)) :
    AbsMomentBound Γ (fun x => Real.log (f x)) (m + 1)
      ((s.card : ℝ) ^ (m + 1) * ((m + 1).factorial * (1 + K))) := by
  have hs := sum (X := fun i x => Real.log (u i (T i x))) s
    (fun i h => (log_of_inverse (hu i h) (hi i h) (m + 1)).comp (ht i h))
  have hp : ∀ᵐ x ∂Γ, ∀ i ∈ s, u i (T i x) ≠ 0 :=
    (Filter.eventually_all_finset s).mpr fun i h =>
      (ht i h).quasiMeasurePreserving.ae ((hu i h).positive.mono fun _ hx => hx.ne')
  apply hs.congr
  filter_upwards [hf, hp] with x hx hpos
  rw [hx, Real.log_prod hpos]

end AbsMomentBound
end UniqueCFT.Observation
end
