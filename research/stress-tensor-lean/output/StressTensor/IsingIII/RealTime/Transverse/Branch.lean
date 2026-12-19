module

public import StressTensor.IsingIII.RealTime.Transverse.Axis
import Mathlib.Tactic.Linarith

/-! Two branches for the ordered stress and a bounded observation.
A fixed positive part of each gap adjacent to the stress is assigned
to its bounded matrix. The unused intervals vary holomorphically. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Transverse

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join)
open scoped InnerProductSpace ComplexConjugate Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) (y : Place) (i j : Fin 3)
    (B : GNS.space R →L[ℂ] GNS.space R) (ξ η : GNS.space R)
    {H K δ ε s : ℝ} {w : ℂ}

def positive (hH : 0 < H) (K : ℝ) (hδ : 0 < δ) (w : ℂ) : ℂ :=
  ⟪ξ, D.gap M y i j hH hδ (E R (w - δ) (B ((timeHeat R).T K η)))⟫_ℂ

def negative (H K : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (w : ℂ) : ℂ :=
  ⟪ξ, E R (H + w) (B (E R (-w - δ) (D.gap M y i j hδ hε (E R (K + w - ε) η))))⟫_ℂ

theorem positive_hol (hH : 0 < H) (K : ℝ) (hδ : 0 < δ) (hw : δ < w.re) :
    DifferentiableAt ℂ (positive D M y i j B ξ η hH K hδ) w := by
  have ha := E_apply (R := R) (g := fun v => v - δ)
    (f := fun _ => B ((timeHeat R).T K η)) (w := w) (by fun_prop)
    (differentiableAt_const _) (by simpa using sub_pos.mpr hw)
  exact (innerSL ℂ ξ).differentiableAt.comp w ((D.gap M y i j hH hδ).differentiableAt.comp w ha)

theorem negative_hol (hδ : 0 < δ) (hε : 0 < ε)
    (hw : δ < -w.re) (hl : -w.re < H) (hr : -w.re < K - ε) :
    DifferentiableAt ℂ (negative D M y i j B ξ η H K hδ hε) w := by
  have ha := E_apply (R := R) (g := fun v => K + v - ε)
    (f := fun _ => η) (w := w) (by fun_prop) (differentiableAt_const _)
    (by simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]; linarith only [hr])
  have hb := E_apply (R := R) (g := fun v => -v - δ) (w := w) (by fun_prop)
    ((D.gap M y i j hδ hε).differentiableAt.comp w ha) (by simpa using sub_pos.mpr hw)
  have hc := E_apply (R := R) (g := fun v => H + v) (w := w) (by fun_prop)
    (B.differentiableAt.comp w hb) (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)
  exact (innerSL ℂ ξ).differentiableAt.comp w hc

theorem positive_real (hH : 0 < H) (K : ℝ) (hδ : 0 < δ) (hs : 0 < s) (hd : δ ≤ s) :
    positive D M y i j B ξ η hH K hδ s =
      ⟪ξ,D.gap M y i j hH hs (B ((timeHeat R).T K η))⟫_ℂ := by
  rw [positive, ← Complex.ofReal_sub, E_real,
    D.gap_shorten M y i j hH hs hH hδ le_rfl hd, sub_self, (timeHeat R).zero]

theorem negative_real (hδ : 0 < δ) (hε : 0 < ε) (hs : 0 < s)
    (hl : 0 < H-s) (hr : 0 < K-s) (hd : δ ≤ s) (he : ε ≤ K-s) :
    negative D M y i j B ξ η H K hδ hε ((-s : ℝ) : ℂ) =
      ⟪(timeHeat R).T (H-s) ξ,B (D.gap M y i j hs hr η)⟫_ℂ := by
  rw [negative, Complex.ofReal_neg, neg_neg, ← sub_eq_add_neg, ← sub_eq_add_neg,
    ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    E_inner hl.le, E_real, E_real]
  have hp : (timeHeat R).T (s-δ) (D.gap M y i j hδ hε ((timeHeat R).T (K-s-ε) η)) =
      D.gap M y i j hs hr η := by
    apply ext_inner_left ℂ
    intro x
    rw [D.gap_shorten M y i j hs hr hδ hε hd he]
    exact (heat_inner (spectrum R) (sub_nonneg.mpr hd) x _).symm
  rw [hp]

end StressTensor.IsingIII.RealTime.Transverse
end
