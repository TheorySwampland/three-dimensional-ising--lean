module

public import UniqueCFT.Lattice.Report.Robust
public import UniqueCFT.Lattice.Report.PinForget
public import UniqueCFT.Lattice.Report.Seam.Cell

/-! Admissible factors on a coarse cell. A complete spin assignment
and an arbitrary small perturbation of a stable letter are both allowed.
Different cells need not use the same likelihood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing QFTModel.Ising3D Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open Annulus (core)
open Entropy (Pattern readPattern)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {D : ℕ} {a r u V ε δ : ℝ}
    {A : Type} [Fintype A] {F : Sensor A}

/-- Reveal a whole cell when pinned or only the supported inner cube
when the observed information consists of a noisy letter. -/
def CellFactor (ν : CriticalState) (a r : ℝ) (D : ℕ) (z : Site)
    (K : SpinConfiguration → ℝ) (ε : ℝ) : Prop :=
  ∃ S : Finset Site, translate (D • z) (core r a) ⊆ S ∧ S ⊆ cell D z ∧
    SpinLocal S K ∧ (∀ σ, 0 ≤ K σ) ∧ Forgets ν S (cell D z) K ε

theorem cellFactor_pin (ν : CriticalState) (ha : 0 < a) (hd : a * (D : ℝ) = 1)
    (hr : 0 < r) (hsmall : r < 1 / 2) (he : 0 ≤ ε) (z : Site) (w : Pattern (cell D z)) :
    CellFactor ν a r D z (Collar.pin w) ε :=
  ⟨cell D z, core_subset_cell ha hd hr hsmall z, Finset.Subset.refl _,
    Collar.pin_local w, Collar.pin_nonneg w, forgets_pin ν w he⟩

theorem StableAt.cellFactor (h : StableAt ν p u V ε δ a F)
    (ha : 0 < a) (hd : a * (D : ℝ) = 1)
    (hr : 0 < r) (hu : r ≤ u) (hv : u ≤ V) (hV : V < 1 / 2)
    (z : Site) (S : Pattern (core u a) → Law A)
    (hs : (microscopic ν (core u a)).mean (fun x => (F.rule ν p a (core u a) x).distance (S x)) ≤ δ)
    (i : A) :
    CellFactor ν a r D z (shiftReading (D • z) (fun σ => (S (readPattern (core u a) σ)).mass i)) ε := by
  have hl : SpinLocal (core u a) (fun σ => (S (readPattern (core u a) σ)).mass i) :=
    (Instrument.onPattern S).locality i
  have h₁ := hr.trans_le hu
  refine ⟨translate (D • z) (core u a), ?_, core_subset_cell ha hd h₁ (hv.trans_lt hV) z,
    hl.shift _, fun _ => (Law.positive _ _).le, ?_⟩
  · exact fun _ hx => mem_translate.mpr (Annulus.core_mono ha hu (mem_translate.mp hx))
  · exact ((h.2 S hs i).translate hl (D • z)).mono (Finset.Subset.refl _)
      (core_subset_cell ha hd (h₁.trans_le hv) hV z) le_rfl

theorem StableAt.original (h : StableAt ν p u V ε δ a F)
    (ha : 0 < a) (hd : a * (D : ℝ) = 1)
    (hr : 0 < r) (hu : r ≤ u) (hv : u ≤ V) (hV : V < 1 / 2)
    (hδ : 0 ≤ δ) (z : Site) (i : A) :
    CellFactor ν a r D z (shiftReading (D • z)
      (fun σ => (F.read (normalizedMagnetization ν p a σ)).mass i)) ε := by
  have ht := h.cellFactor ha hd hr hu hv hV z (F.rule ν p a (core u a))
    (by simpa [Law.distance] using hδ) i
  simpa only [shiftReading, F.rule_eq ν p h.1] using ht

end UniqueCFT.Report
end
