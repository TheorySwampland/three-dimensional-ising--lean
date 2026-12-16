module

public import UniqueCFT.Lattice.Report.Projection.Value

/-! A single touched cell. Its signed replacement is the local
reading times the difference from a constant probability vector.
All contributions from that constant vanish on the untouched exterior
observations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTModel.Ising3D Coupling Lift QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A}
    (h : Fixed P i μ n hn Δ K) (w : Radial.Weight) (a : P.menu.A)
    {V : Set (Point 2)} {mesh : ℕ → ℝ} {u : Lp ℝ 2 μ.toMeasure}

include h in
theorem insert_eq {c : ℝ} (L : Signed P i)
    (he : ∀ᵐ X ∂μ.toMeasure, ∀ y, L.val y X = u X * ((K X).mass y - c))
    (hzero : ∀ (S : Finset Site), 0 ∉ S → ∀ x : Site → P.menu.A,
      (∫ X, u X * Lift.record K S x X ∂μ.toMeasure) = 0)
    (S : Finset Site) (hS : 0 ∈ S) (x : Site → P.menu.A) :
    insert μ K S x L = ∫ X, u X * Lift.record K S x X ∂μ.toMeasure := by
  obtain ⟨_,_,_,hL⟩ := h.support
  have hi (T : Finset Site) :
      Integrable (fun X => u X * Lift.record K T x X) μ.toMeasure :=
    (bounded_record hL μ T x).mul_integrable ((Lp.memLp u).integrable (by norm_num))
  have hz := hzero (S.erase 0) (Finset.notMem_erase _ _) x
  calc
    _ = ∫ X, u X * Lift.record K S x X -
          c * (u X * Lift.record K (S.erase 0) x X) ∂μ.toMeasure := by
      refine integral_congr_ae (he.mono fun X hX => ?_)
      have ha : Lift.record K S x X = (K X).mass (x 0) * Lift.record K (S.erase 0) x X := by
        unfold Lift.record
        rw [← Finset.mul_prod_erase _ _ hS,show latticePoint 1 0 = 0 by ext; simp [latticePoint],
          Coupling.shift_zero]
      dsimp only
      rw [hX,ha]
      ring
    _ = _ := by rw [integral_sub (hi S) ((hi (S.erase 0)).const_mul c),
      integral_const_mul,hz,mul_zero,sub_zero]

theorem value_insert (hw : w.value^2*ratio < 1) (hV : Bornology.IsBounded V)
    (hu : u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure)
    {c : ℝ} (L : Signed P i)
    (he : ∀ᵐ X ∂μ.toMeasure, ∀ y, L.val y X = u X * ((K X).mass y - c))
    (hzero : ∀ (S : Finset Site), 0 ∉ S → ∀ x : Site → P.menu.A,
      (∫ X, u X * Lift.record K S x X ∂μ.toMeasure) = 0) :
    value h w a u = 0 := by
  obtain ⟨_,hU⟩ := physical_uniform h V hV
  have hr : posterior μ K u = response h L := by
    funext x
    refine tendsto_nhds_unique (hU.limit hu x) ((response_limit h L x).congr fun m => ?_)
    rw [insert_eq h L he hzero (box m) (zero_box m),mean]
  rw [value,hr,erase_response h w a hw]

include h in
theorem translated_zero (hμ : IsSubsequentialScalingLimit ν p mesh μ) (z : Site)
    (hzero : ∀ (S : Finset Site), z ∉ S → ∀ x : Site → P.menu.A,
      (∫ X, u X * Lift.record K S x X ∂μ.toMeasure) = 0)
    (S : Finset Site) (hS : 0 ∉ S) (x : Site → P.menu.A) :
    (∫ X, shiftLp hμ (latticePoint 1 (-z)) u X * Lift.record K S x X ∂μ.toMeasure) = 0 := by
  let t := latticePoint 1 z
  let v := shiftLp hμ (latticePoint 1 (-z)) u
  let y := shift (-z) x
  have hz : z ∉ move z S := by
    intro hh
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hh
    have he' : j = 0 := add_left_cancel (he.trans (add_zero z).symm)
    exact hS (he' ▸ hj)
  have hf : shift z y = x := by funext j; simp [y,shift]
  have hp := shift_preserving hμ t
  have he : v ∘ Coupling.shift t =ᵐ[μ.toMeasure] u := by
    refine (hp.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving u (shift_preserving hμ (latticePoint 1 (-z))))).trans ?_
    filter_upwards with X
    simp only [Function.comp_apply,t,← shift_sum,add_neg_cancel,
      show latticePoint 1 0 = 0 by ext; simp [latticePoint],Coupling.shift_zero]
  obtain ⟨_,_,_,hL⟩ := h.support
  rw [← integral_shift hμ t (g := fun X => v X * Lift.record K S x X)
    ((Lp.aestronglyMeasurable v).mul (bounded_record hL μ S x).measurable),
    ← hzero (move z S) hz y]
  refine integral_congr_ae (he.mono fun X hX => ?_)
  dsimp only
  rw [record_move,hf]
  exact congrArg (· * _) hX

end UniqueCFT.Report.Projection
end
