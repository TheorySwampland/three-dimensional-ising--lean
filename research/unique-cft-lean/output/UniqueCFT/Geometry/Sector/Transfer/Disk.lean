module

public import UniqueCFT.Geometry.Sector.Transfer.Extend
public import UniqueCFT.Geometry.Sector.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Each tilted or vertical profile is an ordinary positive parabola.
A valuation on bounded profiles suffices when constant truncations
recover each of those particular parabolas. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Transfer

open Filter Cone Set Wedge
open scoped Topology

/-- The chosen vertical diamond is contained in every admissible disk. -/
structure Disk (t : ℝ) (F : ℝ → ℝ) : Prop where
  form : ∃ a z c, 0 < a ∧ 0 < c ∧ F = parabola a z c
  upper : F ≤ vertical t

variable {t ε a : ℝ} {F : ℝ → ℝ}

theorem Disk.mem (h : Disk t F) : F ∈ below (vertical t) := by
  obtain ⟨a,z,c,ha,hc,rfl⟩ := h.form
  exact ⟨by unfold parabola; fun_prop,⟨c,hc,fun y =>
    le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))⟩,h.upper⟩

theorem vertical_disk (ht : 0 < t) (ha : t ≤ a) : Disk t (vertical a) := by
  have hp := inv_pos.mpr (ht.trans_le ha)
  refine ⟨⟨a⁻¹,0,a⁻¹,hp,hp,?_⟩,fun y => div_le_div_of_nonneg_left (by positivity) ht ha⟩
  funext y
  rw [vertical,parabola,div_eq_mul_inv]
  ring

theorem tilted_disk (ht : 0 < t) (he : ε ∈ Ioc (0:ℝ) 1) (θ : ℝ) :
    Disk t (tilted ε t θ) := by
  let b := ((1 + ε) - (1 - ε)*Real.cos θ)/(2*t)
  let x := (1 - ε)*Real.sin θ/(2*t)
  have hb : 0 < b := by
    refine div_pos (sub_pos.mpr ?_) (by positivity)
    linarith only [he.1,mul_le_of_le_one_right (sub_nonneg.mpr he.2) (Real.cos_le_one θ)]
  have hpos (y) : 0 < tilted ε t θ y := by
    rw [tilted_eq ht]
    exact mul_pos (div_pos (he.1.trans_le (cut_mem he.2 _).1) ht) (by positivity)
  refine ⟨⟨b,x/b,_,hb,hpos (x/b),?_⟩,?_⟩
  · funext y
    let w := ((1 + ε) + (1 - ε)*Real.cos θ)/(2*t)
    change w - 2*x*y + b*y^2 = (w - 2*x*(x/b) + b*(x/b)^2) + b*(y - x/b)^2
    field_simp
    ring
  · rw [← tilted_one t θ]
    exact tilted_mono ht θ he.2

variable {H : (ℝ → ℝ) → ℝ}

theorem profile_pair (ht : 0 < t) (he : ε ∈ Ioc (0:ℝ) 1)
    (h : ProfileValue Level.bounded H)
    (hd : ∀ Q, Disk t Q → Clipped H Q) {L : ℝ → ℝ}
    (hl : ∀ a, t ≤ a → H (vertical a) = L a) :
    ProfilePair ε t (fun θ => H (tilted ε t θ)) L := by
  have hq := vertical_disk ht le_rfl
  have hu : ProfileValue (below (vertical t)) (extend H) :=
    extension h hq.mem (hd _ hq)
  have heq {Q : ℝ → ℝ} (hq' : Disk t Q) : extend H Q = H Q :=
    tendsto_nhds_unique (tendsto_extend h hq.mem (hd _ hq) hq'.mem) (hd _ hq')
  exact ⟨_,_,hu,fun θ => ⟨(tilted_disk ht he θ).mem,heq (tilted_disk ht he θ)⟩,
    fun a ha => ⟨(vertical_disk ht ha.1).mem,(heq (vertical_disk ht ha.1)).trans (hl _ ha.1)⟩⟩

end UniqueCFT.Geometry.Sector.Transfer
end
