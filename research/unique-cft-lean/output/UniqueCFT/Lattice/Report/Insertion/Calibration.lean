module

public import UniqueCFT.Lattice.Report.Insertion.Combined
public import UniqueCFT.Lattice.Report.Insertion.Record
public import UniqueCFT.Lattice.Report.Lift.Tangent

/-! At an actual fixed kernel the fine posterior derivative is the
single coarse signed posterior. The gain in the fixed equation is
the gain of the radial step, including its calibration convention. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory QFTModel.Ising3D Response.Block Filter
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A}
    {μ : FieldLaw} {K : Kernel P.menu.A} {Δ : ℝ}
    (D : Radial.Step P n w a) (u : Radial.Space P.menu.A)
    (O : Finset Site) (x : Site → P.menu.A)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hK : ∀ᵐ X ∂μ.toMeasure, after P D.slot K n D.positive Δ (D.gain u) X = K X)
    (hs : IsScaleCovariant μ Δ)

include hs in
theorem integral_fine (hn : 0 < n) {f : TemperedField → ℝ} (hf : Integrable f μ.toMeasure) :
    (∫ X, f (fine n hn Δ X) ∂μ.toMeasure) = ∫ X, f X ∂μ.toMeasure := by
  have hp := fine_preserving hs hn
  have ht := integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [hp.map_eq] at ht
  exact ht.symm

include h hK hs

theorem coarse_mass :
    weighted D u O x (priorMass μ K a (cells n O)) (fun _ => 1) =
      Projection.mass μ K O x := by
  obtain ⟨_,_,_,hμ,_⟩ := h.realized
  obtain ⟨_,_,_,hl⟩ := h.support
  obtain ⟨hi,he⟩ := table_constant D u O x hl μ (fun _ => 1)
  rw [← he,← integral_fine hs D.positive hi,Projection.mass]
  apply integral_congr_ae
  filter_upwards [blockMass_ae hμ D u hK] with X hX
  rw [table_unit]
  exact Finset.prod_congr rfl fun j _ => hX j x

theorem coarse_response (hi : Interior P D.slot n) (hO : 0 ∈ O)
    (L : Direction P D.slot) (β : ℝ) :
    (∑ k : Index n, signedBack μ K D u O x (Projection.signed L) k.val) +
        finiteBack μ K D u O x (gainTest D u x β) =
      Projection.insert μ K O x (Projection.signed (responseDirection h hi L (D.gain u) β)) /
        Projection.mass μ K O x := by
  obtain ⟨_,_,_,hμ,_⟩ := h.realized
  obtain ⟨ht,he⟩ := combined_integral D u O x h hO L β
  rw [← he,coarse_mass D u O x h hK hs,← integral_fine hs D.positive ht]
  refine congrArg (· / _) (integral_congr_ae ?_)
  filter_upwards [blockMass_ae hμ D u hK] with X hX
  rw [combined_factor D u O x hO]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => hX j x)

end UniqueCFT.Report.Lift
end
