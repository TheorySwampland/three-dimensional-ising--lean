module

public import UniqueCFT.Analysis.Rigidity.Ward.Regulated
import Mathlib.Tactic.Abel

/-! The contribution from the new slot of a Ward identity is the
negative divergence of the velocity when the slot generator kills
its argument. The remaining drive commutes with the weight. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config place extend)
open MeasureTheory

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : E →L[ℝ] E} {w : E} {K : Kernel (Option ι) E V} {x : Config ι} {z : Position}

def driveAt (Y : Velocity) (D : E →L[ℝ] E) (x : Config ι)
    (G : (ι → E) → V) (v : ι → E) :=
  ∑ i, Y.scale (place x i) • (G (slot D v i) - (3:ℝ) • G v)

theorem driveAt_smul (Y : Velocity) (D : E →L[ℝ] E) (x : Config ι)
    (G : (ι → E) → V) (v : ι → E) (a : ℝ) :
    driveAt Y D x (fun u => a • G u) v = a • driveAt Y D x G v := by
  simp only [driveAt,Finset.smul_sum,smul_sub]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_comm a (Y.scale _),smul_comm a (Y.scale _),
    smul_comm a (3:ℝ)]

omit [Fintype ι] in
theorem slot_some (D : E →L[ℝ] E) (v : ι → E) (w : E) (i : ι) :
    slot D (extendSlots v w) (some i) = extendSlots (slot D v i) w := by
  funext j
  cases j with
  | none => simp [slot]
  | some j => by_cases h : j = i <;> simp [slot,h]

theorem drive_extend (Y : Velocity) (h : Slots K (extend x z)) (hw : D w = 0) (v : ι → E) :
    drive Y D K (extend x z) (extendSlots v w) =
      driveAt Y D x (fun u => K (extend x z) (extendSlots u w)) v -
        (3*Y.scale z) • K (extend x z) (extendSlots v w) := by
  have hn : K (extend x z) (slot D (extendSlots v w) none) = 0 := by
    rw [slot,extendSlots_none,hw]
    exact h.zero _ _
  rw [drive,Fintype.sum_option,hn,Profile.place_none,zero_sub,smul_neg,←mul_smul,
    mul_comm (Y.scale _),add_comm,←sub_eq_add_neg]
  simp only [driveAt,slot_some,Profile.place_some]

theorem driveAt_integral (Y : Velocity) (D : E →L[ℝ] E) (x : Config ι)
    (G : (ι → E) → Position → V) (hg : ∀ v, Integrable (G v)) (v : ι → E) :
    Integrable (fun z => driveAt Y D x (fun u => G u z) v) ∧
      (∫ z, driveAt Y D x (fun u => G u z) v) =
        driveAt Y D x (fun u => ∫ z, G u z) v := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun z => Y.scale (place x i) • (G (slot D v i) z - (3:ℝ) • G v z)) :=
    ((hg _).sub ((hg v).smul (3:ℝ))).smul (Y.scale (place x i))
  unfold driveAt
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : Integrable (fun z => (3:ℝ) • G v z) := (hg v).smul (3:ℝ)
  rw [integral_smul,integral_sub (hg _) hh,integral_smul]

end UniqueCFT.Rigidity.Ward
end
