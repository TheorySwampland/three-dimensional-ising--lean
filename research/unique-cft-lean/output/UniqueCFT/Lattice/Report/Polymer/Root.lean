module

public import UniqueCFT.Lattice.Report.Polymer.Private
public import UniqueCFT.Lattice.Report.Polymer.Joint
public import UniqueCFT.Lattice.Report.HiddenTail
public import UniqueCFT.Lattice.Report.Automatic
import Mathlib.Tactic.Linarith

/-! Read the reciprocal rooted probability ratio from the hidden
marginal. The factor depends only on the actual spin pattern and is
uniformly bounded by the fixed probability floor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Set MeasureTheory Mixing
open Entropy (Pattern readPattern)
open Instrument (likelihood conditioned)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {W : Allowed P D} {J : Finset Site}

def ratio (W : Allowed P D) (a b : P.menu.A) (y : Pattern (Seam.cell D 0)) :=
  (spinLaw W 0 y).mass a / (spinLaw W 0 y).mass b

theorem ratio_le (W : Allowed P D) (a b : P.menu.A) (y : Pattern (Seam.cell D 0)) :
    |ratio W a b y| ≤ 1/(P.menu.floor/2) := by
  let q := spinLaw W 0 y
  rw [ratio,abs_of_pos (div_pos (q.positive a) (q.positive b))]
  exact div_le_div₀ zero_le_one (q.le_one a) (half_pos P.menu.pos) (spinLaw_lower W 0 y b)

theorem ratio_mean (W : Allowed P D) (a : P.menu.A) (x : Site → P.menu.A)
    (hJ : 0 ∈ J) :
    weightedMean ν (likelihood W.copies J x) (ratio W a (x 0) ∘ readPattern (Seam.cell D 0)) =
      (conditioned W.copies ν.val (J.erase 0) x (W.copies 0)).mass a /
        (conditioned W.copies ν.val (J.erase 0) x (W.copies 0)).mass (x 0) := by
  have hh : likelihood W.copies J x = fun σ => likelihood W.copies (J.erase 0) x σ *
      ((W.copies 0).kernel σ).mass (x 0) :=
    funext fun σ => (Finset.prod_erase_mul J
      (fun i => ((W.copies i).kernel σ).mass (x i)) hJ).symm
  rw [weightedMean,hh,conditioned,
    div_div_div_cancel_right₀ (Instrument.likelihood_integral_pos W.copies ν.val (J.erase 0) x).ne']
  apply congrArg (· / _)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [Function.comp_apply]
  rw [ratio,spinLaw_eq,mul_assoc,mul_div_cancel₀ _ (((W.copies 0).kernel σ).positive (x 0)).ne']

end UniqueCFT.Report.Polymer

namespace UniqueCFT.Report.Hidden

open QFTModel.Ising3D Set MeasureTheory Mixing Polymer
open Entropy (readPattern)
open Instrument (likelihood conditioned)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {W : Allowed P D} (H : Hidden W) {J I : Finset Site}

def reportRatio (a b : P.menu.A) (v : H.State 0) : ℝ := ratio W a b v.1

theorem ratio_average (a : P.menu.A) (x : Site → P.menu.A)
    (u : H.Mask) (hJ : 0 ∈ J) (hu : u 0 = none) :
    (H.kernel x u hJ hu).mean (H.reportRatio a (x 0)) =
      weightedMean ν (H.evidence J x u) (ratio W a (x 0) ∘ readPattern (Seam.cell D 0)) := by
  rw [← pinLaw_average ν (H.evidence_local J x u)]
  simp only [Law.mean,kernel,marginal,reportRatio,Fintype.sum_prod_type,← Finset.sum_mul,
    ← Finset.mul_sum,Law.total,mul_one]

theorem free_ratio (a : P.menu.A) (x : Site → P.menu.A) (hJ : 0 ∈ J) :
    (H.kernel x (fun _ => none) hJ rfl).mean (H.reportRatio a (x 0)) =
      (conditioned W.copies ν.val (J.erase 0) x (W.copies 0)).mass a /
        (conditioned W.copies ν.val (J.erase 0) x (W.copies 0)).mass (x 0) := by
  rw [H.ratio_average]
  exact ratio_mean W a x hJ

theorem pinned_ratio (a : P.menu.A) (x : Site → P.menu.A)
    (u : HiddenState H.State) (hI : I ⊆ J) (hi : 0 ∈ I) :
    (H.density J).observation I (fun b v => (H.reportRatio a b v : ℂ)) x u =
      ((H.kernel x (H.pins I u) (hI hi) (H.pins_free hi u)).mean (H.reportRatio a (x 0)) : ℂ) := by
  simp only [Density.observation,H.density_field hI hi,Law.mean,Complex.ofReal_sum,Complex.ofReal_mul]

end UniqueCFT.Report.Hidden
end
