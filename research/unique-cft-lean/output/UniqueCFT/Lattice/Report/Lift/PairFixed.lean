module

public import UniqueCFT.Lattice.Report.Lift.PairTower
public import UniqueCFT.Lattice.Report.Lift.Successor
public import UniqueCFT.Lattice.Report.Projection.Tower

/-! A fixed continuum channel supplies both mixed laws of a genuine
transition. Its encoded input consequently satisfies the posterior
tower law for every exponentially local reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift.Sound

open QFTModel.Ising3D Radial Filter MeasureTheory
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w v : Weight} {a : P.menu.A} {D : Step P n w a}
    {μ : FieldLaw} {K : Kernel P.menu.A} {good : ℕ → Prop}
    {Δ C : ℝ} {f : (Site → P.menu.A) → ℝ}
    (h : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (stable : step D μ Δ K =ᵐ[μ.toMeasure] K) (hf : BoxBound v C f)

include h hk stable hf

theorem pair_tower (O : Finset Site) (x : Site → P.menu.A) :
    pair μ K a (D.reverse (encoded P μ K w a) f) O x =
      ∑ z : ↥(cells n O) → P.menu.A,
        pair μ K a f (cells n O) (Update.fill _ a z) *
          factor D (encoded P μ K w a) O x (Update.fill _ a z) := by
  obtain ⟨_,_,_,_,hm,hY,hr⟩ := h.successor hk stable
  exact hm.pair_tower hY hk.support hr (hm.tendsto_radial w a) hf O x

theorem tower : Projection.Tower μ K D (encoded P μ K w a) f :=
  h.pair_tower hk stable hf

end UniqueCFT.Report.Lift.Sound
end
