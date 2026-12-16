module

public import UniqueCFT.Entropy.Repair.Join.WindowWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The opposite shoulder is paid by the angular work of the reference.
No lower bound on the aperture survives in the final comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join

open Geometry Sweep Sweep.Shoulder MeasureTheory Real Set

variable {S : Finset Site → ℝ} {M N s u r β φ : ℝ}

theorem window_gap (h : StripEntropy S M) (hr : 0 < r) (u : ℝ)
    (hb : 0 < β) (hp : β < π) :
    β * (r^2 * ∫ φ in Ioc (3*β/8) (β/2),
      fromLeft S r β u β (rise r φ)) ≤ 64 * Shoulder.payment S r u β := by
  let f := fun φ => fromLeft S r β u β (rise r φ)
  have hn : ∀ φ, 0 ≤ f φ := fun _ => fromLeft_nonneg h.submod h.site _ _ _ _ _
  have hs : Ioc (3*β/8) (β/2) ⊆ Ioc 0 β :=
    Ioc_subset_Ioc (by linarith only [hb]) (half_le_self hb.le)
  have hi : IntegrableOn (fun φ => (1 - cos φ) * f φ) (Ioc 0 β) :=
    ((integrable_gap h.site r u β 0 β).continuousOn_mul
      (continuous_const.sub continuous_cos).continuousOn).1
  have hg : β^2 * (∫ φ in Ioc (3*β/8) (β/2), f φ) ≤
      64 * (∫ φ in Ioc 0 β, (1 - cos φ) * f φ) := by
    have hk := setIntegral_mono_set hi (.of_forall fun φ =>
      mul_nonneg (sub_nonneg.mpr (cos_le_one φ)) (hn φ)) hs.eventuallySubset
    apply le_trans _ (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 64))
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_mono_ae ((integrable_gap h.site r u β _ _).1.const_mul _)
      ((hi.mono_set hs).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [←mul_assoc 64]
    exact mul_le_mul_of_nonneg_right (window_cosine hb hp hθ) (hn θ)
  have hsin := sin_pos_of_pos_of_lt_pi hb hp
  have hy : 0 ≤ ray S r u β :=
    div_nonneg (integral_nonneg fun _ => fromLeft_nonneg h.submod h.site _ _ _ _ _) hsin.le
  have ht := tan_pos_of_pos_of_lt_pi_div_two (half_pos hb)
    (by linarith only [hp] : β/2 < π/2)
  rw [Shoulder.payment,←mul_div_assoc,le_div_iff₀ hb]
  unfold f at hg
  linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg r),
    mul_nonneg (mul_pos (mul_pos hr ht) hsin).le hy]

theorem referenceCost_le (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hn : 0 < N) (hs : 0 < s) (u : ℝ) (hb : 0 < β) (hp : β < π)
    {D : ℝ} (hd : 0 ≤ D) (hd' : D = s + u) :
    referenceCost S N s u β ≤
      8 * ((reference h hf hn hs u hb hp hd).wedge +
        D / s * referenceSlice S (N*s) β) +
      16 * (reference h hf hn hs u hb hp hd).cost := by
  have hv := mul_pos hn hs
  have h₁ := window_isolated h hf he hv hb hp
  have h₂ := window_gap h hv (N*u) hb hp
  have heq (x : ℝ) : β * ((s+u) * (N^2*s*x)) = D/s * (β * ((N*s)^2*x)) := by
    rw [hd']
    field_simp
  rw [referenceCost_split h,reference_wedge,reference_cost,heq,heq]
  have hu := div_nonneg hd hs.le
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hu)
    (mul_le_mul_of_nonneg_left h₂ hu)).trans_eq (by ring)

end UniqueCFT.Entropy.Repair.Join
end
