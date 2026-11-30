module

public import NonzeroQFT.TorusBoundaryComparison
public import NonzeroQFT.TorusBoxConditionalFactor
public import NonzeroQFT.TorusBoxConditionalSum
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Analysis.SpecificLimits.Basic

/-! A periodic spin outside a fixed embedded box cannot be more strongly correlated
with the center than the plus-boundary magnetization of that box. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open StatMech.Ising Filter

/-- Exact disintegration of the periodic Gibbs law. Its exterior marginal is a
strictly positive probability vector, and each conditional expectation is the native
cube Gibbs expectation with the exterior signs induced by that exterior assignment. -/
theorem exists_torusBox_exterior_marginal (r k : ℕ) (hside : 2 * (r + 1) < 2 ^ (k + 2))
    (β : ℝ) : ∃ π : TorusBoxExterior r k → ℝ, (∀ o, 0 < π o) ∧ (∑ o, π o = 1) ∧
    ∀ f : ((Fin 3 → ZMod (2 ^ (k + 2))) → Bool) → ℝ,
      (∑ σ, f σ * torusBoxGibbsWeight β σ) / (∑ σ, torusBoxGibbsWeight β (k := k) σ) =
        ∑ o, π o * boxExteriorExpectation r β (torusBoxBoundary r k o)
          (fun i => f ((torusBoxSplit r k hside).symm (o,i))) := by
  classical
  let e := torusBoxSplit r k hside
  let W := torusBoxGibbsWeight (k := k) β
  let w (o : TorusBoxExterior r k) := boxExteriorWeight r β (torusBoxBoundary r k o)
  let D := ∑ σ, W σ
  have hD : 0 < D := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hw (o : TorusBoxExterior r k) : 0 < ∑ i, w o i :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  obtain ⟨Z,hZ,hfactor⟩ := torusBoxWeight_factor r k hside β
  have hσ (o i) : W (e.symm (o,i)) = Z o * w o i := hfactor o i
  have hnorm : D = ∑ o, Z o * ∑ i, w o i := by
    change (∑ σ, W σ) = _
    rw [← e.symm.sum_comp W, Fintype.sum_prod_type]
    simp only [hσ, Finset.mul_sum]
  refine ⟨fun o => Z o * (∑ i, w o i) / D, fun o => div_pos (mul_pos (hZ o) (hw o)) hD, ?_, ?_⟩
  · rw [← Finset.sum_div, ← hnorm, div_self hD.ne']
  · intro f
    change (∑ σ, f σ * W σ) / D = _
    rw [weighted_sum_eq_conditional_means e W Z w f hw hσ, Finset.sum_div]
    refine Finset.sum_congr rfl fun o _ => ?_
    change _ = Z o * (∑ i, w o i) / D * ((∑ i, f (e.symm (o,i)) * w o i) / ∑ i, w o i)
    ring

/-- After fixing the exterior torus spins, the far spin is a constant sign and the
origin sees the signed boundary of the embedded finite cube. Averaging the uniform
plus-boundary comparison over exterior assignments gives the periodic two-point bound. -/
theorem torusBoxTwoPoint_le_plus_of_far (r k : ℕ) (hside : 2 * (r + 1) < 2 ^ (k + 2))
    {β : ℝ} (hβ : 0 ≤ β) {z : Fin 3 → ZMod (2 ^ (k + 2))} (hz : z ∉ torusBoxImage r k) :
    torusBoxTwoPoint β 0 z ≤ boxExpectation r β .plus (fun σ => localSpin .plus σ 0) := by
  classical
  let e := torusBoxSplit r k hside
  let b := torusBoxBoundary r k
  let w (o : TorusBoxExterior r k) (i : BoxConfig r) := boxExteriorWeight r β (b o) i
  let sign (o : TorusBoxExterior r k) : ℝ := if o ⟨z, hz⟩ then 1 else -1
  have h0 : (0 : Site) ∈ box r := by simp [box, Fintype.mem_piFinset]
  have hφ : torusBoxMap k (0 : Site) = 0 := by ext j; simp [torusBoxMap]
  have hcenter (o : TorusBoxExterior r k) (i : BoxConfig r) :
      spin (e.symm (o,i)) 0 = localSpin .plus i 0 := by
    unfold spin
    rw [← hφ, torusBoxSplit_symm_interior r k hside o i ⟨0,h0⟩]
    simp [localSpin,h0]
  have hfar (o : TorusBoxExterior r k) (i : BoxConfig r) :
      spin (e.symm (o,i)) z = sign o := by
    unfold spin
    rw [torusBoxSplit_symm_exterior r k hside o i ⟨z,hz⟩]
  obtain ⟨Z,hZ,hfactor⟩ := torusBoxWeight_factor r k hside β
  apply weighted_average_le_of_conditionals e (torusBoxGibbsWeight β) Z w
    (fun σ => spin σ 0 * spin σ z) _
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty) (fun o => (hZ o).le)
    (fun o => Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty) hfactor
  intro o
  have hcomp := abs_boxExteriorExpectation_origin_le_plus r hβ (b o)
    (fun x _ => abs_torusBoxBoundary_le_one r k o x)
  simp only [hcenter,hfar]
  have hsum :
      (∑ i : BoxConfig r, localSpin .plus i 0 * sign o * w o i) =
      sign o * ∑ i : BoxConfig r, localSpin .plus i 0 * w o i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, mul_div_assoc]
  change sign o * boxExteriorExpectation r β (b o) _ ≤ _
  apply le_trans _ hcomp
  cases h : o ⟨z,hz⟩
  · simpa [sign,h] using neg_le_abs (boxExteriorExpectation r β (b o) (fun σ => localSpin .plus σ 0))
  · simpa [sign,h] using le_abs_self (boxExteriorExpectation r β (b o) (fun σ => localSpin .plus σ 0))

/-- For a fixed radius the one-site enlargement embeds in every sufficiently large torus. -/
theorem eventually_torusBoxTwoPoint_le_plus_of_far (r : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ᶠ k : ℕ in atTop, ∀ z ∉ torusBoxImage r k,
      torusBoxTwoPoint β 0 z ≤ boxExpectation r β .plus (fun σ => localSpin .plus σ 0) := by
  have hlim : Tendsto (fun k : ℕ => 2 ^ (k + 2) : ℕ → ℕ) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp (tendsto_add_atTop_nat 2)
  filter_upwards [hlim.eventually_gt_atTop (2 * (r + 1))] with k hk z hz
  exact torusBoxTwoPoint_le_plus_of_far r k hk hβ hz

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
