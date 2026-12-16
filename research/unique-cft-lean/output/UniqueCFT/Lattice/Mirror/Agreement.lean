module

public import UniqueCFT.Lattice.Mirror.Restore
public import UniqueCFT.Lattice.Mixing.Force

/-! Agreement crossings can be estimated on the original free graph.
Each terminal is wired to its own mirror image and no other wiring
is imposed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

open Mixing
open scoped Classical

variable (M : FoldedGraph V E) {U W : Finset V}

private theorem forced_expansion (hm : Splits M) (hu : U ⊆ M.front) (hw : W ⊆ M.front)
    (F : (V → Bool) → ℝ) (hf : Reads (U ∪ W) F) :
    (∑ S ∈ M.side.powerset, if U ∪ W ⊆ S ∪ M.plane then
      spinAvg (fun σ => (doubled M.half).fieldWeight (S ∪ M.plane) 0 1 0 σ *
        (if fkWired U W σ then F σ else 0)) * (doubled M.half).Z (M.side \ S) 0 else 0) =
      2 ^ M.side.card * spinAvg (fun σ => M.full.fieldWeight Finset.univ 0 1 0 σ *
        (if fkWired (reflectBoth M U) (reflectBoth M W) σ then F σ else 0)) := by
  rw [← weight_eq, ← sector_expansion M hm]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : U ∪ W ⊆ S ∪ M.plane
  · have he (σ τ : V → Bool) : F (restore M S σ τ) = F σ := by
      refine hf _ _ fun x hx => ?_
      rw [restore_front M S _ _ (Finset.union_subset hu hw hx), ite_eq_left (h hx)]
    simp only [h, ite_true, restore_wired M hu hw, true_and, he, ← weight_eq,
      spinAvg_mul_const, spinAvg_const_mul, spinAvg_weight, partition]
    have hz (σ : V → Bool) (a : ℝ) :
        weight (doubled M.half) (S ∪ M.plane) σ * (doubled M.half).Z (M.side \ S) 0 * a =
          weight (doubled M.half) (S ∪ M.plane) σ * a * (doubled M.half).Z (M.side \ S) 0 :=
      mul_right_comm _ _ _
    simp only [hz, spinAvg_mul_const]
  · simp [h, restore_wired M hu hw, spinAvg]

private def forced (U W : Finset V) :=
  forcedWeight (doubled M.half) (doubled M.half) M.side M.plane ∅ U W

private theorem forced_sum (hm : Splits M) (hu : U ⊆ M.front) (hw : W ⊆ M.front) :
    (∑ S ∈ M.side.powerset, forced M U W S) =
      2 ^ M.side.card * fkWiredZ M.full Finset.univ (fkWired (reflectBoth M U) (reflectBoth M W)) := by
  simpa only [forced, forcedWeight, Finset.union_empty, fkWiredZ] using
    forced_expansion M hm hu hw (fun _ => 1) (fun _ _ _ => rfl)

private theorem forced_pair (hm : Splits M) (hu : U ⊆ M.front) (hw : W ⊆ M.front)
    {x y : V} (hx : x ∈ U) (hy : y ∈ W) :
    (∑ S ∈ M.side.powerset, forced M U W S * fkWiredConnection (doubled M.half)
      (S ∪ M.plane) U W) =
      2 ^ M.side.card * spinAvg (fun σ => M.full.fieldWeight Finset.univ 0 1 0 σ *
        (if fkWired (reflectBoth M U) (reflectBoth M W) σ then
          DSS.sgn (σ x) * DSS.sgn (σ y) else 0)) := by
  have hlocal : Reads (U ∪ W) (fun σ => DSS.sgn (σ x) * DSS.sgn (σ y)) := by
    intro σ τ h
    dsimp only
    rw [h x (Finset.mem_union_left _ hx), h y (Finset.mem_union_right _ hy)]
  rw [← forced_expansion M hm hu hw _ hlocal]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [forced, forcedWeight, Finset.union_empty]
  split
  · rw [fkWiredConnection_eq_wiredPair _ _ hx hy, mul_right_comm, mul_div_cancel₀ _
      (fkWiredZ_pos _ _ (fkWired_nonempty U W)).ne']
  · rw [zero_mul]

/-- The agreement-sector crossing is dominated by the separately
wired two-point function in the original, unfolded graph. -/
theorem agree_le_wired (hm : Splits M) (hu : U ⊆ M.front) (hw : W ⊆ M.front)
    (hne : U.Nonempty) (hne' : W.Nonempty) :
    agree M U W ≤ fkWiredConnection M.full Finset.univ (reflectBoth M U) (reflectBoth M W) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hne'
  let g := doubled M.half
  have h : agree M U W ≤
      (∑ S ∈ M.side.powerset, forced M U W S * fkWiredConnection g (S ∪ M.plane) U W) /
        (∑ S ∈ M.side.powerset, forced M U W S) := by
    rw [agree, sectorAvg, ← typeMass_sum]
    simpa only [typeMass, partition, agreeAt, sectorWeight, Finset.union_empty, forced, g]
      using sector_crossing_le g g M.side M.plane ∅ U W (Finset.union_subset hu hw)
  refine h.trans_eq ?_
  have hx' : x ∈ reflectBoth M U := Finset.mem_union_left _ hx
  have hy' : y ∈ reflectBoth M W := Finset.mem_union_left _ hy
  dsimp only [g]
  rw [forced_pair M hm hu hw hx hy, forced_sum M hm hu hw,
    fkWiredConnection_eq_wiredPair _ _ hx' hy', mul_div_mul_left _ _ (by positivity)]

end UniqueCFT.Mirror
end
