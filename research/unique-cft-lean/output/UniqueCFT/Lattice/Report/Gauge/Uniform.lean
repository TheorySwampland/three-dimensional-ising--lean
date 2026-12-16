module

public import UniqueCFT.Lattice.Report.Gauge.Conditional

/-! Uniform projection at every positive width. The finitely many
widths below the asymptotic estimate are covered by strict positivity
of each finite spin pattern. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing Filter Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D n k j s : ℕ} {z i : Site} {I J T S U : Finset Site}
    {F G X Y : Reading} {r C ρ ε δ m t : ℝ}

open Entropy (Pattern readPattern)

private def inverseMass (ν : CriticalState) (S : Finset Site) :=
  ∑ a : Pattern S, ((microscopic ν S).mass a)⁻¹

private theorem inverseMass_nonneg (ν : CriticalState) (S : Finset Site) :
    0 ≤ inverseMass ν S :=
  Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Law.positive _ _).le

private theorem pointwise (ν : CriticalState) (hf : SpinLocal S F) (σ : SpinConfiguration) :
    |F σ| ≤ inverseMass ν S * (∫ τ, |F τ| ∂ν.val.toMeasure) := by
  let a := readPattern S σ
  let p := microscopic ν S
  let g (x : Pattern S) := |F (extendSpin S x)|
  have hm : p.mean g = ∫ τ, |F τ| ∂ν.val.toMeasure := by
    rw [micro_mean]
    exact integral_congr_ae (.of_forall fun τ => congrArg abs (hf.factor τ))
  have hu : p.mass a * |F σ| ≤ p.mean g := by
    rw [← show g a = |F σ| from congrArg abs (hf.factor σ)]
    exact Finset.single_le_sum (f := fun x => p.mass x * g x)
      (fun _ _ => mul_nonneg (p.positive _).le (abs_nonneg _)) (Finset.mem_univ a)
  have hi : (p.mass a)⁻¹ ≤ inverseMass ν S :=
    Finset.single_le_sum (f := fun x => (p.mass x)⁻¹)
      (fun _ _ => inv_nonneg.mpr (p.positive _).le) (Finset.mem_univ a)
  have h₁ := hu.trans_eq hm
  exact ((le_inv_mul_iff₀ (p.positive a)).mpr h₁).trans
    (mul_le_mul_of_nonneg_right hi (integral_nonneg (fun _ => abs_nonneg _)))

theorem Forecast.mono (h : Forecast ν D r C) (hc : C ≤ t) : Forecast ν D r t := by
  intro z F hf
  obtain ⟨Q,hq,hQ,he⟩ := h z F hf
  exact ⟨Q,hq,fun σ => (hQ σ).trans
    (mul_le_mul_of_nonneg_right hc (integral_nonneg fun _ => abs_nonneg _)),he⟩

private theorem initial_forecast (ν : CriticalState) (hd : 0 < D) (hr : 0 < r) (hu : r < 1/2) :
    Forecast ν D r (inverseMass ν (cell D 0)) := by
  intro z F hf
  have ht := hf.mono (core_subset_cell (by positivity) (inv_mul_cancel₀ (by positivity)) hr hu z)
  refine ⟨F,ht,?_,fun _ _ _ _ => rfl⟩
  intro σ
  have h₀ : SpinLocal (cell D 0) (shiftReading (-(D • z)) F) := by
    refine (ht.shift _).mono ?_
    intro i hi
    exact mem_centered (z := z) |>.mp (by rw [add_zero]; exact hi)
  have he := pointwise ν h₀ (fun i => σ (i + D • z))
  rw [← ht.abs.integral_translate ν (-(D • z))]
  simpa only [shiftReading,neg_add_cancel,add_zero,add_assoc] using he

theorem uniform_forecast (ν : CriticalState) (hr : 0 < r) (hu : r < 1/2) :
    ∃ C > (0:ℝ), ∀ D : ℕ, 0 < D → Forecast ν D r C := by
  obtain ⟨C,hc,h⟩ := late_forecast ν hr hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let A := fun k => inverseMass ν (cell k 0)
  have ha (k) : 0 ≤ A k := inverseMass_nonneg _ _
  have hs : 0 ≤ ∑ k ∈ Finset.range N, A k := Finset.sum_nonneg fun k _ => ha k
  refine ⟨C + ∑ k ∈ Finset.range N, A k,add_pos_of_pos_of_nonneg hc hs,?_⟩
  intro D hd
  rcases le_or_gt N D with h'|h'
  · exact (hN D h').mono (le_add_of_nonneg_right hs)
  exact (initial_forecast ν hd hr hu).mono (le_add_of_nonneg_of_le hc.le
    (Finset.single_le_sum (f := A) (fun k _ => ha k) (Finset.mem_range.mpr h')))

end UniqueCFT.Report.Gauge
end
