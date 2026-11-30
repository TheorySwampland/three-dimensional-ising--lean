module

public import NonzeroQFT.TorusBoxConditionalBonds
public import NonzeroQFT.TorusBoxConditionalEnergy
public import NonzeroQFT.TorusBoxConditionalSplit

/-! Conditioning the periodic Gibbs weight on the spins outside an embedded cube. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators
open StatMech.Ising

/-- With all exterior spins fixed, the only interior dependence of the
periodic Gibbs weight is the cube weight with those exterior spins. -/
theorem torusBoxWeight_factor (r k : ℕ) (hside : 2 * (r + 1) < 2 ^ (k + 2)) (β : ℝ) :
    ∃ Z : TorusBoxExterior r k → ℝ, (∀ o, 0 < Z o) ∧ ∀ o i,
      torusBoxGibbsWeight β ((torusBoxSplit r k hside).symm (o, i)) =
        Z o * boxExteriorWeight r β (torusBoxBoundary r k o) i := by
  classical
  let S (o : TorusBoxExterior r k) (i : BoxConfig r) :=
    spin ((torusBoxSplit r k hside).symm (o, i))
  let productOnBond (o : TorusBoxExterior r k) (i : BoxConfig r)
      (e : (Fin 3 → ZMod (2 ^ (k + 2))) × Fin 3) := S o i e.1 * S o i (e.1 + Pi.single e.2 1)
  let B := torusBoxTouchedBonds r k
  let outside (o : TorusBoxExterior r k) := ∑ e ∈ Bᶜ, productOnBond o (fun _ => false) e
  refine ⟨fun o => Real.exp (β * outside o), fun _ => Real.exp_pos _, ?_⟩
  intro o i
  have hout (x : Fin 3 → ZMod (2 ^ (k + 2))) (hx : x ∉ torusBoxImage r k) :
      S o i x = S o (fun _ => false) x := by
    unfold S spin
    rw [torusBoxSplit_symm_exterior r k hside o i ⟨x,hx⟩,
      torusBoxSplit_symm_exterior r k hside o (fun _ => false) ⟨x,hx⟩]
  have hfar : ∑ e ∈ Bᶜ, productOnBond o i e = outside o := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hends : e.1 ∉ torusBoxImage r k ∧ e.1 + Pi.single e.2 1 ∉ torusBoxImage r k := by
      simpa [B, torusBoxTouchedBonds, not_or] using he
    exact congrArg₂ (· * ·) (hout _ hends.1) (hout _ hends.2)
  have hnear : ∑ e ∈ B, productOnBond o i e =
      ∑ b ∈ plusBoxBonds r, boxExteriorSpin r (torusBoxBoundary r k o) i b.1 *
        boxExteriorSpin r (torusBoxBoundary r k o) i (boxBondTarget b) := by
    rw [show B = _ from torusBoxTouchedBonds_eq_image r k,
      Finset.sum_image (torusBoxBondMap_injOn r k hside)]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hs, ht⟩ := plusBoxBonds_endpoints hb
    change S o i (torusBoxMap k b.1) * S o i (torusBoxMap k b.1 + Pi.single b.2 1) = _
    rw [← torusBoxMap_add_step]
    exact congrArg₂ (· * ·) (torusBoxSplit_spin r k hside o i _ hs)
      (torusBoxSplit_spin r k hside o i _ ht)
  rw [torusBoxGibbsWeight, boxExteriorWeight_eq_bonds, ← Real.exp_add, ← mul_add]
  apply congrArg (fun t : ℝ => Real.exp (β * t))
  calc
    _ = ∑ e, productOnBond o i e := (Fintype.sum_prod_type _).symm
    _ = _ := by rw [← Finset.sum_compl_add_sum B, hfar, hnear]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
