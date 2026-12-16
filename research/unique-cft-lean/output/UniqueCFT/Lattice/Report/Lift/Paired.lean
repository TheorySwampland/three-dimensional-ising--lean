module

public import UniqueCFT.Lattice.Report.Lift.Width
public import UniqueCFT.Lattice.Report.Lift.Support
public import UniqueCFT.Lattice.Report.Lift.Test
import Mathlib.Tactic.Linarith

/-! Two continuum kernels are sampled on the same microscopic field.
Coincident coordinates are allowed, so a limit of products also
records the squared norm of either conditional mean. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D
open scoped Classical Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {s t : ℕ → ℕ} {μ : FieldLaw} {K H : Kernel P.menu.A}
    {W V : ∀ j, Allowed P (s j)}

def Paired (s : ℕ → ℕ) (W V : ∀ j, Allowed P (s j)) (μ : FieldLaw)
    (K H : Kernel P.menu.A) : Prop :=
  ∀ (S T : Finset Site) (x y : Site → P.menu.A) (F : TemperedField →ᵇ ℝ),
    Tendsto (fun j => ∫ σ, F (normalizedMagnetization ν p (s j:ℝ)⁻¹ σ) *
      Instrument.likelihood (W j).copies S x σ * Instrument.likelihood (V j).copies T y σ
      ∂ν.val.toMeasure) atTop (𝓝 (∫ X, F X * record K S x X * record H T y X ∂μ.toMeasure))

theorem Paired.mixed (h : Paired s W V μ K H) : Mixed s W μ K := by
  intro S x F
  simpa only [Instrument.likelihood,record,Finset.prod_empty,mul_one] using h S ∅ x x F

theorem Paired.symm (h : Paired s W V μ K H) : Paired s V W μ H K := by
  intro S T x y F
  simpa only [mul_right_comm] using h T S y x F

structure Eligible (P : Protocol ν p) (i : P.menu.I) (μ : FieldLaw)
    (K : Kernel P.menu.A) : Prop where
  support : Local K (P.menu.radius i)
  lower : Floor K (3/4*P.menu.floor)
  flip : Parity K P.menu.flip
  near : (∫ X, (K X).distance ((P.menu.rule i).sensor.read X) ∂μ.toMeasure) < P.menu.slack

theorem Eligible.subset {n : ℕ} {hn : 0 < n} {Δ : ℝ}
    (h : Fixed P i μ n hn Δ K)
    (hd : (∫ X, (K X).distance ((P.menu.rule i).sensor.read X) ∂μ.toMeasure) < P.menu.slack) :
    Eligible P i μ K := by
  obtain ⟨_,_,hr,hs⟩ := h.support
  exact ⟨hs.mono hr.le, fun X b => (show 3/4*P.menu.floor ≤ P.menu.floor by
    linarith only [P.menu.pos]).trans (h.lower X b),h.flip,hd⟩

theorem Width.comp (h : Width ν p μ s) (ht : Tendsto t atTop atTop) :
    Width ν p μ (s ∘ t) :=
  ⟨fun j => h.pos (t j), h.late.comp ht,
    ⟨⟨fun j => h.field.1.1 (t j),h.field.1.2.comp ht⟩,h.field.2.comp ht⟩⟩

end UniqueCFT.Report.Lift
end
