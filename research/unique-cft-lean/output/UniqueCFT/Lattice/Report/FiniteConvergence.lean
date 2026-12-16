module

public import UniqueCFT.Lattice.Report.Settles
public import UniqueCFT.Lattice.Report.ConditionalTail
import NonzeroQFT.AtlasUpperCubeGeometry
import IsingI.Harnack.Cut
import Mathlib.Tactic.Linarith

/-! For physical orbits, convergence of cylinder probabilities also
forces convergence of all one-site conditional probabilities. There is
a common geometric modulus, and every finite denominator is bounded
away from zero along the whole sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box mem_box_iff_latticeRadius_le)
open Instrument (likelihood conditioned)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {O : Orbit P s n}

theorem central_covers (S : Finset Site) : ∃ m, S ⊆ Seam.cell m 0 := by
  obtain ⟨r, hr⟩ := (eventually_subset_box S).exists
  refine ⟨2*r+1, fun x hx => Seam.mem_cell.mpr fun j => ?_⟩
  have he := (IsingI.Harnack.coord_bound x j).trans
    (mem_box_iff_latticeRadius_le.mp (hr hx))
  simp only [smul_zero, sub_zero]
  omega

theorem Allowed.record_lower (W : Allowed P s) (S : Finset Site) (x : Site → P.menu.A) :
    (P.menu.floor / 2)^S.card ≤ ∫ σ, likelihood W.copies S x σ ∂ν.val.toMeasure := by
  have hh (σ) : (P.menu.floor / 2)^S.card ≤ likelihood W.copies S x σ := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => (half_pos P.menu.pos).le)
      (fun _ _ => W.lower _ _)
  simpa using integral_mono (integrable_const _) ((Instrument.likelihood_local _ _ _).integrable
    ν.val) hh

namespace Orbit

theorem Converges.record (h : O.Converges) (S : Finset Site) (x : Site → P.menu.A) :
    ∃ c > 0, Tendsto (fun k => ∫ σ, likelihood (O.state k).copies S x σ ∂ν.val.toMeasure)
      atTop (𝓝 c) := by
  obtain ⟨m, hm⟩ := central_covers S
  let f := fun y : ↥S → P.menu.A => if y = S.restrict x then (1:ℝ) else 0
  obtain ⟨c, hc⟩ := h.mean m (Instrument.restrictReading hm f)
  have ht : Tendsto (fun k => ∫ σ, likelihood (O.state k).copies S x σ ∂ν.val.toMeasure)
      atTop (𝓝 c) := by
    apply hc.congr
    intro k
    let K := (O.state k).copies
    have he : (O.law m k).mean (Instrument.restrictReading hm f) =
        ((Instrument.array (fun i : ↥S => K i.val)).law ν.val).mean f := by
      unfold law Response.Block.entries
      rw [Instrument.law_mean, Instrument.law_mean]
      exact integral_congr_ae (ae_of_all _ (Instrument.projection_average K hm f))
    rw [he]
    simp [Law.mean, f, K]
    apply integral_congr_ae
    exact ae_of_all _ fun σ => Finset.prod_coe_sort S
      (fun i => (((O.state k).copies i).kernel σ).mass (x i))
  exact ⟨c, (pow_pos (half_pos P.menu.pos) S.card).trans_le (ge_of_tendsto ht
    (.of_forall fun k => (O.state k).record_lower S x)), ht⟩

theorem Converges.finite (h : O.Converges) {S : Finset Site} {i : Site} (hi : i ∉ S)
    (x : Site → P.menu.A) (b : P.menu.A) :
    ∃ c : ℝ, Tendsto (fun k => (conditioned (O.state k).copies ν.val S x
      ((O.state k).copies i)).mass b) atTop (𝓝 c) := by
  let _ : MeasurableSpace P.menu.A := ⊤
  obtain ⟨d, hd, ht⟩ := h.record S x
  obtain ⟨c, _, hu⟩ := h.record (insert i S) (Function.update x i b)
  refine ⟨c/d, (hu.div ht hd.ne').congr fun k => ?_⟩
  rw [Instrument.conditioned_eq_ratio _ _ _ _ hi b, ← record_insert hi,
    Instrument.table_record, Instrument.table_record]
  rfl

theorem Converges.settles (h : O.Converges) : O.Settles := by
  intro i x b
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨m, hm⟩ := (P.tendsto_tail.eventually_lt_const
    (show 0 < ε / 4 by positivity)).exists
  let S := (around i m).erase i
  have hi : i ∉ S := Finset.notMem_erase _ _
  obtain ⟨c, hc⟩ := h.finite hi x b
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hc (ε / 4) (by positivity))
  have hd (k) (hk : N ≤ k) : |((O.state k).conditional i x).mass b - c| < ε / 2 := by
    have ht := (O.state k).tail (n := m) hi (Finset.Subset.refl _) (x := x) (y := x)
      (fun _ _ => rfl) b
    have hu := hN k hk
    rw [Real.dist_eq] at hu
    rw [abs_sub_comm] at ht
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (ht.trans_lt hm) hu).trans_eq (by ring))
  refine ⟨N, fun j hj k hk => ?_⟩
  rw [Real.dist_eq]
  apply (abs_sub_le _ c _).trans_lt
  rw [abs_sub_comm c]
  exact (add_lt_add (hd j hj) (hd k hk)).trans_eq (by ring)

theorem settles_iff : O.Settles ↔ O.Converges := ⟨Settles.converges, Converges.settles⟩

end Orbit
end UniqueCFT.Report
end
