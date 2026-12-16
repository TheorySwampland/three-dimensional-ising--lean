module

public import UniqueCFT.Analysis.Rigidity.Profile.Envelope
public import Mathlib.Data.Fintype.Option

/-! Coordinates for finitely many marked points. The new mark in an
extended configuration has index none. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

abbrev Vector := Fin 3 → ℝ
abbrev Config (ι : Type*) := Point (ι × Fin 3)

variable {ι : Type*}

def place (x : Config ι) (i : ι) : Vector := fun k => x (i,k)

def extend (x : Config ι) (z : Vector) : Config (Option ι) :=
  fun j => match j.1 with
    | none => z j.2
    | some i => x (i,j.2)

def drop (y : Config (Option ι)) : Config ι := fun j => y (some j.1,j.2)

theorem place_none (x : Config ι) (z : Vector) : place (extend x z) none = z := rfl

theorem place_some (x : Config ι) (z : Vector) (i : ι) :
    place (extend x z) (some i) = place x i := rfl

theorem drop_extend (x : Config ι) (z : Vector) : drop (extend x z) = x := rfl

theorem extend_drop (y : Config (Option ι)) : extend (drop y) (place y none) = y := by
  funext j
  rcases j with ⟨_|i,k⟩ <;> rfl

theorem continuous_place (i : ι) : Continuous (fun x : Config ι => place x i) :=
  continuous_pi fun k => continuous_apply (i,k)

theorem continuous_extend (x : Config ι) : Continuous (extend x) := by
  apply continuous_pi
  rintro ⟨_|i,k⟩
  · exact continuous_apply k
  exact continuous_const

theorem extend_axis [DecidableEq ι] (x : Config ι) (z : Vector) (i : Fin 3) (t : ℝ) :
    extend x (z+t • Pi.single i 1) = extend x z + t • Pi.single (none,i) 1 := by
  funext j
  rcases j with ⟨_|k,r⟩ <;> simp [extend,Pi.single_apply]

variable [Fintype ι]

theorem place_dist_le (x y : Config ι) (i : ι) : dist (place x i) (place y i) ≤ dist x y :=
  (dist_pi_le_iff dist_nonneg).mpr fun k => dist_le_pi_dist x y (i,k)

theorem place_norm_le (x : Config ι) (i : ι) : ‖place x i‖ ≤ ‖x‖ := by
  simpa only [show place (0 : Config ι) i = 0 from rfl,dist_zero_right] using place_dist_le x 0 i

end UniqueCFT.Rigidity.Profile
end
