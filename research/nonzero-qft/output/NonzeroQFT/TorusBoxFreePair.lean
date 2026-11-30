module

public import NonzeroQFT.TorusBoxFreeComparison
public import NonzeroQFT.TorusBoxConditionalEdges
public import NonzeroQFT.TorusBoxConditionalEnergy

/-! The free-box two-point function is dominated by the two-point function on
a periodic dyadic torus containing the cube. -/

public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

theorem boxExpectation_free_pair_le_torusBoxTwoPoint {β : ℝ} (hβ : 0 ≤ β)
    {r k : ℕ} (hside : 2 * r < 2 ^ (k + 2)) {x y : Site} (hx : x ∈ box r) (hy : y ∈ box r) :
    boxExpectation r β .free (fun σ => localSpin .free σ x * localSpin .free σ y) ≤
      torusBoxTwoPoint β (torusBoxMap k x) (torusBoxMap k y) :=
  boxExpectation_free_pair_le_periodicExpectation r (torusBoxMap k) (torusMap_injectiveOn_box r k hside)
    (fun v j => v + (Pi.single j 1 : Fin 3 → ZMod (2 ^ (k + 2)))) (fun b _ => torusBoxMap_add_step k b.1 b.2) hβ hx hy

end ConstructiveQFT.Model.Ising3D.ScalingLimit
