module

public import NonzeroQFT.InsertionOSLabel
public import NonzeroQFT.InsertionOSEndpoint

/-! The labeled test at a word endpoint of the reflected insertion chain. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open OsterwalderSchraderAxiom

variable {m : FieldMirror} {v : Point 2} {t : ℝ}

/-- The endpoint label selects the original test translated by the full insertion chain,
with reflection on side zero. -/
theorem chainTest_endpoint (hv : IsForwardNormal m v) (ht : 0 ≤ t) (b : Probe m)
    (u : Word m) (N : ℕ) (a : Fin u.length × Fin 2) :
    chainTest hv ht b u N (Fin.natAdd N a.1, a.2) =
      endpointTransform m (((N : ℝ) * t) • v) (decide (a.2 = 0)) (u.get a.1).val := by
  simp [chainTest, endpointTransform, Fin.append_right, iterate_shift_val]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
