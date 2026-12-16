module

public import UniqueCFT.Geometry.Roll.ForwardEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth arclength parametrizations of the three paths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Real

def arcPoint (d u s : ℝ) : ℂ := ⟨u*d*sin (s/d),d*(1-cos (s/d))⟩

def arcVector (d u s : ℝ) : ℂ := ⟨u*cos (s/d),sin (s/d)⟩

theorem straight_travel : Travel Complex.ofReal (fun _ => 1) where
  center := Complex.ofRealCLM.contDiff
  speed := contDiff_const
  first s := hasDerivAt_id' s
  second s := hasDerivAt_const s (0:ℝ)
  unit _ := by simp

theorem arc_travel {d u : ℝ} (hd : 0 < d) (hu : u^2 = 1) :
    Travel (arcPoint d u) (arcVector d u) where
  center := by
    have h : ContDiff ℝ 1 (fun s : ℝ => (u*d*sin (s/d),d*(1-cos (s/d)))) := by fun_prop
    exact Complex.equivRealProdCLM.symm.contDiff.comp h
  speed := by
    have h : ContDiff ℝ 1 (fun s : ℝ => (u*cos (s/d),sin (s/d))) := by fun_prop
    exact Complex.equivRealProdCLM.symm.contDiff.comp h
  first s := by
    convert ((((hasDerivAt_id' s).div_const d).sin).const_mul (u*d)) using 1
    · rfl
    change u*cos (s/d) = _
    field_simp
  second s := by
    convert ((((hasDerivAt_id' s).div_const d).cos.const_sub 1).const_mul d) using 1
    · rfl
    change sin (s/d) = _
    field_simp
  unit s := by
    change (u*cos (s/d))^2 + sin (s/d)^2 = 1
    rw [mul_pow,hu,one_mul,add_comm,sin_sq_add_cos_sq]

theorem arc_front (d : ℝ) : (fun s => center d (-(s/d))) = arcPoint d 1 := by
  funext s
  apply Complex.ext <;> simp [center,arcPoint]

theorem arc_rear (d : ℝ) : (fun s => center d (s/d)) = arcPoint d (-1) := by
  funext s
  apply Complex.ext <;> simp [center,arcPoint]

end UniqueCFT.Geometry.Roll
end
