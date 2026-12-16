module

public import UniqueCFT.Geometry.Sector.Corners
public import UniqueCFT.Geometry.Sector.TiltLimit
import Mathlib.Tactic.Ring

/-! # Dimensionless profiles and exhaustion by smaller disks -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Set Filter
open scoped Topology

variable {a b c t z : ℝ} {F A B C D : Profile}

theorem parabola_scale (a c t z y : ℝ) :
    a * parabola t z c y = parabola (a*t) z (a*c) y := by
  simp only [parabola]
  ring

theorem Fits.rescaled (h : Fits c t z F) (ha : 0 < a) : Fits (a*c) (a*t) z (a • F) :=
  ⟨continuous_const.smul h.continuous, fun y => mul_le_mul_of_nonneg_left (h.lower y) ha.le,
   fun y => (mul_le_mul_of_nonneg_left (h.upper y) ha.le).trans_eq (parabola_scale a c t z y)⟩

theorem Corners.rescaled (h : Corners c t z A B C D) (ha : 0 < a) :
    Corners (a*c) (a*t) z (a • A) (a • B) (a • C) (a • D) :=
  h.map (fun F => a • F) (fun _ h => h.rescaled ha)
    (fun _ _ he y hy => congrArg (a * ·) (he y hy))
    (fun _ _ he y hy => congrArg (a * ·) (he y hy))

theorem Trimmed.rescaled (h : Trimmed c t z F) (a : ℝ) : Trimmed (a*c) (a*t) z (a • F) := by
  obtain ⟨δ,M,hδ,hM⟩ := h
  exact ⟨δ,M,hδ,fun y hy => (congrArg (a * ·) (hM y hy)).trans (parabola_scale a c t z y)⟩

theorem scaled_mono (h : 0 ≤ F) (ha : 0 < a) (hab : a ≤ b) :
    sector (a⁻¹ • F) a ⊆ sector (b⁻¹ • F) b := by
  intro p hp
  exact ⟨cone_anti (fun y => mul_le_mul_of_nonneg_right
    (inv_anti₀ ha hab)
    (h y)) hp.1, lt_of_lt_of_le hp.2 hab⟩

theorem scaled_exhaust (h : 0 ≤ F) (hb : 0 < b) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Ioo 0 b) (hl : Tendsto u atTop (𝓝 b)) :
    sector (b⁻¹ • F) b = ⋃ n, sector ((u n)⁻¹ • F) (u n) := by
  refine Subset.antisymm ?_ (iUnion_subset fun n => scaled_mono h (hu n).1 (hu n).2.le)
  intro p hp
  obtain ⟨d,hd,hp'⟩ := cone_scale_exhaust hp.1
  have ht : b⁻¹ < (1+d) * b⁻¹ := lt_mul_of_one_lt_left (inv_pos.mpr hb)
    (lt_add_of_pos_right _ hd)
  obtain ⟨n,hn,hb'⟩ := ((hl.eventually (lt_mem_nhds (show height 0 p < b from hp.2))).and
    ((hl.inv₀ hb.ne').eventually (gt_mem_nhds ht))).exists
  rw [smul_smul] at hp'
  exact mem_iUnion.mpr ⟨n,cone_anti (fun y => mul_le_mul_of_nonneg_right hb'.le (h y)) hp',hn⟩

end UniqueCFT.Geometry.Sector
end
