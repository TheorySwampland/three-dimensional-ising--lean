module

public import UniqueCFT.Entropy.Repair.Join.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each translated subinterval is charged to the last quarter of
the half-window for the reference, and to the full half-window for
the discrepancy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Half

open Geometry Geometry.FourArc Geometry.RepairField Sweep Set MeasureTheory Real

variable {S : Finset Site → ℝ} {M N R r a β x y c : ℝ} {G : CapGraph}
    (h : Half) (f : ℝ → ℝ)

theorem piece (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (hp : Patch G (N*R) (N*r) a)
    (hb : 0 < β) (ht : β < π) (hx : 3*β/8 ≤ x) (hy : y ≤ β/2) (hxy : x ≤ y) :
    (∫ φ in (f a+x)..(f a+y), (field hs.site G N).drop
      (h.vertex R r a) (h.start a) (h.signed R r) h.dir φ) ≤
      N^2*|h.signed R r| * (∫ φ in Ioc (3*β/8) (β/2), h.charge S N R r a β φ) +
      N^2*|h.signed R r| * ∫ φ in Ioc 0 (β/2), h.error f S N R r a β φ := by
  let P := N^2*|h.signed R r|
  have hv : 0 ≤ P := mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hh : Ioc x y ⊆ Ioc (3*β/8) (β/2) := Ioc_subset_Ioc hx hy
  have hi : Ioc (3*β/8) (β/2) ⊆ Ioc 0 (β/2) := Ioc_subset_Ioc (by linarith only [hb]) le_rfl
  have hc := h.charge_integrable hs.site N R r a β
  have hm := h.error_integrable f hs.site N R r a β
  have hl := setIntegral_mono_set (hc.mono_set hi)
    ((ae_restrict_mem measurableSet_Ioc).mono fun φ hφ => h.charge_nonneg hs he hn hR hr a hb ht
      (hi hφ)) (.of_forall fun _ hz => hh hz)
  have hu := setIntegral_mono_set hm (.of_forall fun _ => abs_nonneg _)
    (.of_forall fun _ hz => hi (hh hz))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hl hv)
    (mul_le_mul_of_nonneg_left hu hv))
  let D := (field hs.site G N).drop (h.vertex R r a) (h.start a) (h.signed R r) h.dir
  have hd : IntervalIntegrable (fun φ => D (f a + φ)) volume x y := by
    have hd' : IntervalIntegrable D volume (f a+x) (f a+y) :=
      RepairField.integrable_drop _ _ _ _ _ _ _
    simpa only [add_sub_cancel_left] using hd'.comp_add_left (f a)
  have he₁ := ((hc.mono_set (hh.trans hi)).const_mul P)
  have he₂ := ((hm.mono_set (hh.trans hi)).const_mul P)
  rw [←intervalIntegral.integral_comp_add_left,intervalIntegral.integral_of_le hxy,
    ←integral_const_mul,←integral_const_mul,←integral_add he₁ he₂]
  apply integral_mono_ae hd.1 (he₁.add he₂)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
  have hx' := hi (hh hφ)
  exact h.drop_le f hs hf he hn hR hr hp ht
    ⟨hx'.1.le,hx'.2.trans (half_le_self hb.le)⟩

theorem payment (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (hp : Patch G (N*R) (N*r) a)
    (hb : 0 < β) (ht : β < π) (ha : a ≤ 4*c*β)
    (hx : 3*β/8 ≤ x) (hy : y ≤ β/2) (hxy : x ≤ y) :
    a * ((R+r) * ∫ φ in (f a+x)..(f a+y), (field hs.site G N).drop
      (h.vertex R r a) (h.start a) (h.signed R r) h.dir φ) ≤
      4*c * referenceCost S N |h.signed R r| (h.other R r) β +
        (h.link f).cost S N R r a β := by
  have hu := add_pos hR hr
  have hv := h.piece f hs hf he hn hR hr hp hb ht hx hy hxy
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hu.le) hp.tiny.pos.le).trans ?_
  rw [mul_add,mul_add,h.error_payment,add_le_add_iff_right,
    ← h.charge_payment S N hR hr a,← mul_assoc (4*c) β]
  apply mul_le_mul_of_nonneg_right ha
  refine mul_nonneg hu.le (mul_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    (integral_nonneg_of_ae ?_))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
  exact h.charge_nonneg hs he hn hR hr a hb ht
    ⟨by linarith only [hb,hφ.1],hφ.2⟩

end UniqueCFT.Entropy.Repair.Join.Half
end
