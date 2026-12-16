module

public import UniqueCFT.Entropy.Loop.Fillet.Weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrals of the two velocities against a reading of the left
shoulder. The reading may also be an absolute value. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real MeasureTheory

variable {s u β : ℝ} {G j : ℝ → ℝ}

/-- Two coordinate descriptions of the same reading on the moving arc
and its straight continuation. -/
structure Reading (s u β : ℝ) (G j : ℝ → ℝ) : Prop where
  arc : ∀ φ ∈ Ioc 0 β, G (arcX s u β φ) = j (rise s φ)
  tail : ∀ y ∈ Ioi (rise s β), G (tailX s u β y) = j y

namespace Reading

theorem abs (h : Reading s u β G j) :
    Reading s u β (fun x => |G x|) (fun y => |j y|) :=
  ⟨fun x hx => congrArg _root_.abs (h.arc x hx),fun y hy => congrArg _root_.abs (h.tail y hy)⟩

private theorem tail_left (hb : β ∈ Ioc 0 (1/2:ℝ)) {y : ℝ} (hy : y ∈ Ioi (rise s β)) :
    tailX s u β y ≤ -((s+u)*sin β) := by
  rw [tailX,neg_mul]
  exact sub_le_self _ (div_nonneg (sub_nonneg.mpr (le_of_lt hy)) (axis_angle_sin hb).le)

variable (h : Reading s u β G j) (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2:ℝ))
    (hj : IntegrableOn j (Ioi 0))

include h hs hu hb hj

theorem velB_integral :
    IntegrableOn (fun x => velB s u β x * G x) (Iio 0) ∧
      (∫ x in Iio 0, velB s u β x * G x) = (s+u) * ∫ y in Ioi 0, j y := by
  have hr := rise_nonneg hs.le β
  have h₁ : IntegrableOn j (Ioc 0 (rise s β)) := hj.mono_set Ioc_subset_Ioi_self
  have h₂ : IntegrableOn j (Ioi (rise s β)) := hj.mono_set (Ioi_subset_Ioi hr)
  obtain ⟨hi,he⟩ := rise_integral hs hb j
  have hp : IntegrableOn (fun φ => (s+u)*(s*sin φ*j (rise s φ))) (Ioc 0 β) :=
    (hi.mp h₁).const_mul _
  have hq : IntegrableOn (fun y => (s+u)*j y) (Ioi (rise s β)) := h₂.const_mul _
  have hjoint := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h₁ h₂
  rw [Ioc_union_Ioi_eq_Ioi hr,he] at hjoint
  rw [hjoint,mul_add,← integral_const_mul,← integral_const_mul]
  refine integrate_pieces hs hu hb hp hq ?_ ?_ ?_
  · intro φ hφ
    have ht : β-φ ∈ Icc 0 β := ⟨sub_nonneg.mpr hφ.2,sub_le_self _ hφ.1.le⟩
    have hc := (by norm_num : (0:ℝ) < 1/2).trans_le (cos_lower ⟨ht.1,ht.2.trans hb.2⟩)
    rw [h.arc _ hφ,arcX,velB_arc hs ⟨hb.1.le,hb.2⟩ ht,sub_sub_cancel]
    field_simp
  · intro y hy
    have hsin := axis_angle_sin hb
    rw [h.tail _ hy,velB_left hs (tail_left hb hy)]
    field_simp
  · intro x hx
    rw [velB_right hs ⟨hb.1.le,hb.2⟩ hx,zero_mul]

theorem velS_integral :
    IntegrableOn (fun x => velS s u β x * G x) (Iio 0) ∧
      (∫ x in Iio 0, velS s u β x * G x) =
        s*(∫ φ in Ioc 0 β, (1-cos φ)*j (rise s φ)) +
          tan (β/2)*(∫ y in Ioi (rise s β), j y) := by
  have hp := rise_weight_integrable hs hb hj
  have h₂ : IntegrableOn j (Ioi (rise s β)) := hj.mono_set (Ioi_subset_Ioi (rise_nonneg hs.le β))
  have hq : IntegrableOn (fun y => tan (β/2)*j y) (Ioi (rise s β)) := h₂.const_mul _
  rw [← integral_const_mul,← integral_const_mul]
  refine integrate_pieces hs hu hb hp hq ?_ ?_ ?_
  · intro φ hφ
    have ht : β-φ ∈ Icc 0 β := ⟨sub_nonneg.mpr hφ.2,sub_le_self _ hφ.1.le⟩
    have hc := (by norm_num : (0:ℝ) < 1/2).trans_le (cos_lower ⟨ht.1,ht.2.trans hb.2⟩)
    rw [h.arc _ hφ,arcX,velS_arc hs ⟨hb.1.le,hb.2⟩ ht,sub_sub_cancel]
    field_simp
  · intro y hy
    have hsin := axis_angle_sin hb
    rw [h.tail _ hy,velS_left hs (tail_left hb hy),half_weight ⟨hb.1.le,hb.2⟩]
    field_simp
  · intro x hx
    rw [velS_right hs ⟨hb.1.le,hb.2⟩ hx,zero_mul]

end Reading
end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
