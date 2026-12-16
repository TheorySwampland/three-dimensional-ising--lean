module

public import UniqueCFT.Lattice.Report.Arc.Response
public import UniqueCFT.Lattice.Report.Arc.Cells
import Mathlib.Analysis.Normed.Group.Tannery

/-! Summable spatial controls needed to exchange the finite volume
limit with differentiation. The report term is sampled on a sublattice
and takes one of finitely many cylinder scores. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} {c : Base B}

namespace Posterior

variable (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading b n Y) (j : ℕ) (x e : Site → Y)

def PairControl : Prop :=
  ∀ (J V : Local A Y) (x e : Site → Y) (l : A →ₗ[ℝ] ℝ), ∃ b : Site → ℝ,
    Summable b ∧ ∀ (j : ℕ) (i : Site),
      |l (connected w a q T j x e J (shiftA A Y i V))| ≤ b i

def PairSummable (R : Module.End A (Local A Y)) : Prop :=
  ∀ (J V : Local A Y) (l : A →ₗ[ℝ] ℝ) (p : ℕ),
    Summable (fun i : Site => gauge p (coefficient l (limitPair R J (shiftA A Y i V))))

variable {w a q T} {D : Differential A B} [FiniteDimensional ℝ B]

theorem panel_control (hn : 0 < n)
    (h : PairControl w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project))
    (F : Local A Y) (x e : Site → Y) (l : B →ₗ[ℝ] ℝ) :
    ∃ b : Site → ℝ, Summable b ∧ ∀ (j : ℕ) (i : Site),
      |l (panelTerm w a q T j x e D c F i)| ≤ b i := by
  let J := D.project.toLinearMap.rTensor _ F
  choose r hr hb using fun y => h J (D.fineScore c T 0 y) x e l
  have hp (y : Y) (i : Site) : 0 ≤ r y i := (abs_nonneg _).trans (hb y 0 i)
  have hi : Function.Injective (fun i : Site => n • i) := by
    simpa only [add_zero] using cell_injective hn 0
  refine ⟨fun i => ∑ y, r y (n • i),summable_sum fun y _ => (hr y).comp_injective hi,
    fun j i => ?_⟩
  have hu : r (x i) (n • i) ≤ ∑ y, r y (n • i) :=
    Finset.single_le_sum (f := fun y => r y (n • i)) (fun _ _ => hp _ _) (Finset.mem_univ _)
  by_cases hm : i ∈ box j
  · rw [panelTerm,ite_eq_left hm,←D.fineScore_shift]
    exact (hb (x i) j _).trans hu
  rw [panelTerm,ite_eq_right hm,map_zero,abs_zero]
  exact (hp _ _).trans hu

end Posterior

end UniqueCFT.Report.Arc
end
