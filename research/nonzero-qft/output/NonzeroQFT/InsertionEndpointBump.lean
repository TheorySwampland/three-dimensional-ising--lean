module

public import NonzeroQFT.InsertionOSLabel
public import NonzeroQFT.RegularityMoment

/-! Unit-mass support of the original probes after a reflected insertion chain. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open ConstructiveQFT.OsterwalderSchraderAxiom

/-- An endpoint factor is the original unit bump translated by the full chain
length, followed by reflection on the reflected side. -/
theorem chainTest_endpoint_isUnitBumpAt {m : FieldMirror} {ν : Point 2} {t η : ℝ}
    (hm : Isometry m.reflect) (hv : IsForwardNormal m ν) (ht : 0 ≤ t)
    (b : Probe m) (u : Word m) (N : ℕ) {p : Fin u.length → Point 2}
    (hu : ∀ j, IsUnitBumpAt (u.get j).val (p j) η) (j : Fin u.length) (s : Fin 2) :
    IsUnitBumpAt (chainTest hv ht b u N (Fin.natAdd N j, s))
      (if s = 0 then m.reflect (p j + ((N : ℝ) * t) • ν) else p j + ((N : ℝ) * t) • ν) η := by
  have hs := (hu j).shift (((N : ℝ) * t) • ν)
  by_cases h : s = 0
  · simpa only [chainTest, Fin.append_right, iterate_shift_val, ite_eq_left h] using
      hs.reflect_of_isometry hm
  · simpa only [chainTest, Fin.append_right, iterate_shift_val, ite_eq_right h] using hs

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
