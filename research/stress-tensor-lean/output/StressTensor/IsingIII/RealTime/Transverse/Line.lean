module

public import StressTensor.IsingIII.RealTime.Transverse.Glue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Spend each available real part in full on the positive-gap stress
matrix. Only real-time unitaries remain in the adjacent free intervals.
The horizontal strip includes the vertical axis, although the individual
point matrix is evaluated only at strictly positive damping. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Transverse

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join)
open scoped InnerProductSpace ComplexConjugate Topology

section Split

variable {R : WightmanFamily 2} {r s : ℝ} {w : ℂ}

theorem E_cut (hr : r ≤ s) (hs : s ≤ w.re) (x : GNS.space R) :
    (timeHeat R).T (s-r) (E R (w-s) x) = E R (w-r) x := by
  rw [← E_real, ← E_add (by simpa using sub_nonneg.mpr hr)
    (by simpa using sub_nonneg.mpr hs), Complex.ofReal_sub, show (s : ℂ) - r + (w-s) = w-r by ring]

theorem E_cut' (hr : r ≤ s) (hs : s ≤ w.re) (x : GNS.space R) :
    E R (w-s) ((timeHeat R).T (s-r) x) = E R (w-r) x := by
  rw [← E_real, ← E_add (by simpa using sub_nonneg.mpr hs)
    (by simpa using sub_nonneg.mpr hr), Complex.ofReal_sub, sub_add_sub_cancel]

end Split

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {D : Source h p ha} {M : Unit.Model μ R p} {y : Place} {i j : Fin 3}
    {B : GNS.space R →L[ℂ] GNS.space R} {ξ η : GNS.space R}
    {H K d δ ε s t : ℝ} {hH : 0 < H} {F : ℂ → ℂ} {w : ℂ}

namespace Glued

variable (G : Glued D M y i j B ξ η hH K d F)

include G

theorem positive_le (hδ : 0 < δ) (hw : δ ≤ w.re) (hd : |w.im| < d) :
    F w = Transverse.positive D M y i j B ξ η hH K hδ w := by
  have h₁ := half_pos hδ
  have h₂ := half_lt_self hδ
  rw [G.positive h₁ (h₂.trans_le hw) hd, Transverse.positive, Transverse.positive,
    D.gap_shorten M y i j hH hδ hH h₁ le_rfl h₂.le, sub_self, (timeHeat R).zero,
    E_cut h₂.le hw]

theorem negative_le (hδ : 0 < δ) (hε : 0 < ε) (hw : δ ≤ -w.re)
    (hl : -w.re < H) (hr : -w.re ≤ K-ε) (hd : |w.im| < d) :
    F w = Transverse.negative D M y i j B ξ η H K hδ hε w := by
  have h₁ := half_pos hδ
  have h₂ := half_pos hε
  have h₃ := half_lt_self hδ
  have h₄ := half_lt_self hε
  have he (x : GNS.space R) : D.gap M y i j hδ hε x =
      (timeHeat R).T (δ-δ/2) (D.gap M y i j h₁ h₂ ((timeHeat R).T (ε-ε/2) x)) := by
    apply ext_inner_left ℂ
    intro v
    rw [D.gap_shorten M y i j hδ hε h₁ h₂ h₃.le h₄.le]
    exact heat_inner (spectrum R) (sub_nonneg.mpr h₃.le) v _
  have hr' : ε ≤ ((K : ℂ)+w).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith only [hr]
  rw [G.negative h₁ h₂ (h₃.trans_le hw) hl (by linarith) hd,
    Transverse.negative, Transverse.negative, he, E_cut h₄.le hr',
    E_cut' h₃.le (show δ ≤ (-w).re from hw)]

theorem positive_line (hs : 0 < s) (ht : |t| < d) :
    F ((s : ℂ) + t * Complex.I) =
      ⟪ξ,D.gap M y i j hH hs ((evolution R).U (-t) (B ((timeHeat R).T K η)))⟫_ℂ := by
  rw [G.positive_le hs (by simp) (by simpa using ht), Transverse.positive,
    add_sub_cancel_left, E_imag]

theorem negative_line (hs : 0 < s) (hl : 0 < H-s) (hr : 0 < K-s) (ht : |t| < d) :
    F (((-s : ℝ) : ℂ) + t * Complex.I) =
      ⟪(timeHeat R).T (H-s) ξ,(evolution R).U (-t)
        (B ((evolution R).U t (D.gap M y i j hs hr ((evolution R).U (-t) η))))⟫_ℂ := by
  let v := ((-s : ℝ) : ℂ) + t * Complex.I
  have hv : -v.re = s := by simp [v]
  have hd : |v.im| < d := by simpa [v] using ht
  have h₁ : (H : ℂ) + v = ((H-s : ℝ) : ℂ) + t * Complex.I := by
    simp only [v, Complex.ofReal_sub, Complex.ofReal_neg]
    ring
  have h₂ : -v - s = ((-t : ℝ) : ℂ) * Complex.I := by
    simp only [v, Complex.ofReal_neg]
    ring
  have h₃ : (K : ℂ) + v - ((K-s : ℝ) : ℂ) = t * Complex.I := by
    simp only [v, Complex.ofReal_sub, Complex.ofReal_neg]
    ring
  change F v = _
  rw [G.negative_le hs hr (by rw [hv]) (by rw [hv]; exact sub_pos.mp hl)
      (by rw [hv,sub_sub_cancel]) hd, Transverse.negative, h₁, h₂, h₃,
    E_line' hl.le, E_imag, E_imag, neg_neg]
  exact (heat_inner (spectrum R) hl.le ξ _).symm

end Glued

end StressTensor.IsingIII.RealTime.Transverse
end
