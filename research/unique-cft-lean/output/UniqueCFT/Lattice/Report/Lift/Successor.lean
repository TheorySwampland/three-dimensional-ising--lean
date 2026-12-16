module

public import UniqueCFT.Lattice.Report.Lift.Sound
public import UniqueCFT.Lattice.Report.Lift.After
public import UniqueCFT.Lattice.Report.Lift.Transport
import Mathlib.Tactic.Choose

/-! A continuum step at an eligible kernel is the limit of actual
microscopic steps. A stationary kernel therefore supplies two
adjacent realizations of the same magnetic law and a fixed point
of the closed block graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift.Sound

open Filter MeasureTheory QFTModel.Ising3D Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {μ : FieldLaw} {K : Kernel P.menu.A} {good : ℕ → Prop} {Δ : ℝ}
    (h : Sound D μ Δ good) (hk : Eligible P D.slot μ K)

include h hk

theorem adjacent :
    ∃ (s : ℕ → ℕ) (W : ∀ j, Allowed P (s j)) (Y : ∀ j, Allowed P (s j*n)),
      Width ν p μ s ∧ Mixed s W μ K ∧ Mixed (fun j => s j*n) Y μ (step D μ Δ K) ∧
        ∀ j, D.Realized (W j) (Y j) := by
  obtain ⟨s,W,_,hs,hp,hb⟩ := h.inputs hk hk
  choose Y hy using fun j => h.advance (hb j).1 (hb j).2 (W j)
  have hm := hp.left.mixed
  refine ⟨s,W,Y,hs,hm,?_,hy⟩
  exact hm.after hs h.scale D.positive (.of_forall hy) (hm.setting_limit D)

theorem successor (stable : step D μ Δ K =ᵐ[μ.toMeasure] K) :
    ∃ (s : ℕ → ℕ) (W : ∀ j, Allowed P (s j)) (Y : ∀ j, Allowed P (s j*n)),
      Width ν p μ s ∧ Mixed s W μ K ∧ Mixed (fun j => s j*n) Y μ K ∧
        ∀ j, D.Realized (W j) (Y j) := by
  obtain ⟨s,W,Y,hs,hm,hy,hr⟩ := h.adjacent hk
  exact ⟨s,W,Y,hs,hm,hy.congr hs.field stable,hr⟩

theorem encoded_step (B : BlockMap P n w a D.slot D.parameter) :
    encoded P μ K w a ∈ B.domain ∧
      B.step (encoded P μ K w a) = encoded P μ (step D μ Δ K) w a := by
  obtain ⟨_,_,_,_,hm,hy,hr⟩ := h.adjacent hk
  exact hm.blockMap hy B D.positive (.of_forall hr)

theorem encoded_fixed (stable : step D μ Δ K =ᵐ[μ.toMeasure] K)
    (B : BlockMap P n w a D.slot D.parameter) :
    encoded P μ K w a ∈ B.domain ∧ B.step (encoded P μ K w a) = encoded P μ K w a := by
  obtain ⟨_,_,_,_,hm,hy,hr⟩ := h.successor hk stable
  exact hm.blockMap hy B D.positive (.of_forall hr)

end UniqueCFT.Report.Lift.Sound
end
