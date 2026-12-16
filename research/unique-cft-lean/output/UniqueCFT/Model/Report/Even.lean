module

public import UniqueCFT.Model.Report.Local
public import UniqueCFT.Lattice.Report.Insertion.Even
public import UniqueCFT.Selection.ChartResolution

/-! Symmetrization on the source and target does not change the
two-point differential on physical pairs. It therefore gives a compact
derivative for the actual map in the sector seen by the quotient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D Radial
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}

set_option synthInstance.maxHeartbeats 100000

theorem Projection.symmetry_states {u : Space P.menu.A} (hu : u ∈ P.states w a) :
    symmetry P w a u = u := by
  have h : P.states w a ⊆ {x | symmetry P w a x = x} := by
    refine closure_minimal ?_ (isClosed_eq (symmetry P w a).continuous continuous_id)
    rintro _ ⟨_,W,rfl⟩
    exact symmetry_fixed w a W
  exact h hu

theorem derivative_symmetry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} {x : E} {f : E → E} {A : E →L[ℝ] E} (Q : E →L[ℝ] E)
    (h : HasFDerivAtFilter f A (𝓝[B] x ×ˢ 𝓝[B] x))
    (hs : ∀ u ∈ B, Q u = u) (ht : ∀ u ∈ B, Q (f u) = f u) :
    HasFDerivAtFilter f (Q.comp (A.comp Q)) (𝓝[B] x ×ˢ 𝓝[B] x) := by
  apply HasFDerivAtFilter.of_isLittleO
  have hl := (Q.isBigO_comp _ _).trans_isLittleO h.isLittleO
  refine hl.congr' ?_ .rfl
  have hm : ∀ᶠ y in 𝓝[B] x, y ∈ B := self_mem_nhdsWithin
  filter_upwards [hm.prod_mk hm] with y hy
  simp only [map_sub,ContinuousLinearMap.comp_apply,hs _ hy.1,hs _ hy.2,ht _ hy.1,ht _ hy.2]

namespace Radial.Step

variable (D : Step P n w a) {g : Gain P} {V : Set LawProfile}
    {C : Chart P n w a D.slot g V} {u : Space P.menu.A}

theorem even_strict (B : BlockMap P n w a D.slot D.parameter)
    (hn : 32 ≤ n) (hw : w.value^8*(3/4)<1) (hu : u ∈ B.domain) :
    HasFDerivAtFilter B.step (D.evenDerivative u) (𝓝[B.domain] u ×ˢ 𝓝[B.domain] u) :=
  derivative_symmetry (Projection.symmetry P w a) (D.derivative_strict B hn hw hu)
    (fun _ h => Projection.symmetry_states (B.source h))
    (fun _ h => Projection.symmetry_states (B.target h))

theorem chart_even {C : Chart P n w a D.slot g V} (he : C.activeGain = D.parameter)
    (hn : 32 ≤ n) (hw : w.value^8*(3/4)<1) (hu : u ∈ C.block.domain) :
    IsCompactOperator (D.evenDerivative u) ∧
    HasFDerivAtFilter C.block.step (D.evenDerivative u) (𝓝[C.block.domain] u ×ˢ 𝓝[C.block.domain] u) :=
  ⟨D.evenDerivative_compact u (D.derivative_compact (C.asBlock he) hn hw hu),
    D.even_strict (C.asBlock he) hn hw hu⟩

theorem chart_germ (he : C.activeGain = D.parameter) (hn : 32 ≤ n)
    (hw : w.value^8*(3/4)<1) (hu : u ∈ C.block.domain) (hf : C.block.step u = u)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Space P.menu.A →L[ℝ] E} {s : Finset ℝ}
    (hk : ∀ x, φ x = 0 → Tendsto (fun j : ℕ => (D.evenDerivative u ^ j) x) atTop (𝓝 0))
    (hs : ∀ r ∈ s, 1 ≤ r)
    (hx : ∀ x, ∃ c : ℝ → E, Tendsto (fun j : ℕ =>
      φ ((D.evenDerivative u ^ j) x) - ∑ r ∈ s, r^j • c r) atTop (𝓝 0)) :
    ∃ (T : Space P.menu.A → Space P.menu.A) (M : Rigidity.Germ T u),
      M.A = D.evenDerivative u ∧ ∀ᶠ y in 𝓝 u, y ∈ C.block.domain → T y = C.block.step y := by
  obtain ⟨ha,hd⟩ := D.chart_even he hn hw hu
  exact Rigidity.germ_of_expansion hu hf hd ha hk hs hx

end Radial.Step
end UniqueCFT.Report
end
