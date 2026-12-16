module

public import UniqueCFT.Entropy.Repair.Join.WindowCost
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

/-! On the last quarter of a half-angle the sine weight controls the
opening. The isolated error is nonnegative outside this smaller band,
so only the full disk charge on the band needs to be paid. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join

open Geometry Sweep Sweep.Shoulder MeasureTheory Real Set

variable {S : Finset Site → ℝ} {M N s u r β φ : ℝ}

def referenceSlice (S : Finset Site → ℝ) (r β : ℝ) :=
  ∫ φ in Ioc (3*β/8) (β/2), Inner.fullCharge S r φ

theorem measurable_referenceSlice {Ω : Type*} [MeasurableSpace Ω] {x b : Ω → ℝ}
    (h : StripEntropy S M) (hx : Measurable x) (hb : Measurable b) :
    Measurable (fun p => referenceSlice S (x p) (b p)) := by
  let A := {p : Ω × ℝ | 3*b p.1/8 < p.2 ∧ p.2 ≤ b p.1/2}
  have ha : MeasurableSet A := (measurableSet_lt
    (((hb.comp measurable_fst).const_mul 3).div_const 8) measurable_snd).inter
    (measurableSet_le measurable_snd ((hb.comp measurable_fst).div_const 2))
  let F := fun p : Ω × ℝ => Inner.fullCharge S (x p.1) p.2
  have hm : Measurable F := Inner.measurable_fullCharge_params h (hx.comp measurable_fst)
    measurable_snd
  have he (p) : referenceSlice S (x p) (b p) = ∫ θ, A.indicator F (p,θ) := by
    rw [referenceSlice, ← integral_indicator measurableSet_Ioc]
    rfl
  simp_rw [he]
  have ht : Measurable (Function.uncurry (fun p θ => A.indicator F (p,θ))) := hm.indicator ha
  exact ht.stronglyMeasurable.integral_prod_right.measurable

theorem window_sine (hb : 0 < β) (hp : β < π) (hx : φ ∈ Ioc (3*β/8) (β/2)) :
    β ≤ 8 * sin φ := by
  have hz : 0 ≤ φ := by linarith only [hb,hx.1]
  have hk : 1/2 ≤ (2:ℝ)/π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
  linarith only [hb,hx.1,mul_le_mul_of_nonneg_right hk hz,
    mul_le_sin hz (by linarith only [hx.2,hp] : φ ≤ π/2)]

theorem window_cosine (hb : 0 < β) (hp : β < π) (hx : φ ∈ Ioc (3*β/8) (β/2)) :
    β^2 ≤ 64 * (1 - cos φ) := by
  have ht := tail_weight (half_pos hb) ((half_le_self hb.le).trans_lt hp)
    (show φ ∈ Icc (β/2/2) (β/2) from ⟨by linarith only [hx.1,hb],hx.2⟩)
  linarith only [ht,mul_le_mul_of_nonneg_left (window_sine hb hp hx) hb.le]

theorem window_charge_integrable (h : SiteBound S M) (r a b : ℝ) :
    IntegrableOn (Inner.fullCharge S r) (Ioc a b) := by
  refine Integrable.of_bound (Inner.measurable_fullCharge S r).aestronglyMeasurable
    (r^2*(2*M)) ?_
  filter_upwards with θ
  rw [Real.norm_eq_abs]
  exact Inner.fullCharge_abs_le h _ _

theorem window_isolated (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hr : 0 < r) (hb : 0 < β) (hp : β < π) :
    β * (r^2 * ∫ φ in Ioc (3*β/8) (β/2), isolated S r β φ) ≤
      8 * (soloError S r β + referenceSlice S r β) := by
  have hs : Ioc (3*β/8) (β/2) ⊆ Ioc 0 (β/2) :=
    Ioc_subset_Ioc_left (by linarith only [hb])
  have hi : IntegrableOn (fun φ => sin φ * (r^2 * isolated S r β φ)) (Ioc 0 (β/2)) :=
    (((integrable_isolated h.site r β 0 (β/2)).const_mul (r^2)).continuousOn_mul
      continuous_sin.continuousOn).1
  have hj := window_charge_integrable h.site r 0 (β/2)
  have hk : (∫ φ in Ioc (3*β/8) (β/2), sin φ * (r^2 * isolated S r β φ) -
      Inner.fullCharge S r φ) ≤ soloError S r β := by
    apply setIntegral_mono_set (hi.sub hj) _ hs.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [Pi.zero_apply, Pi.sub_apply, sub_nonneg, mul_left_comm, ← mul_assoc]
    exact isolated_fullCharge h hf he hr hb hp ⟨hθ.1,hθ.2.trans (half_le_self hb.le)⟩
  rw [integral_sub (hi.mono_set hs) (hj.mono_set hs)] at hk
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hk) (by norm_num : (0:ℝ) ≤ 8))
  rw [←integral_const_mul,←integral_const_mul,←integral_const_mul]
  apply integral_mono_ae
    (((integrable_isolated h.site r β _ _).1.const_mul _).const_mul _)
    ((hi.mono_set hs).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have hn := isolated_nonneg h he hr hb hp
    ⟨(hs hθ).1.le,hθ.2.trans (half_le_self hb.le)⟩
  rw [←mul_assoc 8]
  exact mul_le_mul_of_nonneg_right (window_sine hb hp hθ) (mul_nonneg (sq_nonneg _) hn)

end UniqueCFT.Entropy.Repair.Join
end
