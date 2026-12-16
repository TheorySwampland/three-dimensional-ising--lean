module

public import UniqueCFT.Lattice.Report.Response.Sensor
public import UniqueCFT.Lattice.Report.Projection
public import UniqueCFT.Lattice.Report.Perturb
import Mathlib.Tactic.Linarith

/-! Perturbing a local letter rule in mean changes the signed magnetic
response in proportion to that error. This remains true when any number
of auxiliary labels have been appended to the odd bit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter MeasureTheory QFTModel.Ising3D
open Entropy (Pattern readPattern)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {r R u a K c : ℝ}
    {A : Type*} [Fintype A] {S : Finset Site} {L : Functional}

/-- Expected score of a finite pattern rule, read on the original spins. -/
def output (T : Pattern S → Law A) (H : A → ℝ) (σ : SpinConfiguration) :=
  (T (readPattern S σ)).mean H

theorem output_local (T : Pattern S → Law A) (H : A → ℝ) : Mixing.SpinLocal S (output T H) :=
  fun _ _ h => congrArg (fun y => (T y).mean H) (funext fun i => h i.val i.property)

theorem Calibrated.change (h : Calibrated ν R a K L) (hk : 0 < K)
    (hs : S ⊆ Annulus.core R a) (T W : Pattern S → Law A) {H : A → ℝ}
    (hh : ∀ i, |H i| ≤ 1) :
    |L (output W H) - L (output T H)| ≤
      K * (microscopic ν S).mean (fun x => (T x).distance (W x)) := by
  rw [← map_sub]
  have hl : Mixing.SpinLocal (Annulus.core R a) (output W H - output T H) := by
    intro σ τ he
    exact congrArg₂ (· - ·) ((output_local W H).mono hs σ τ he) ((output_local T H).mono hs σ τ he)
  apply (h.bound _ hl).trans
  apply mul_le_mul_of_nonneg_left _ hk.le
  have he := (microscopic ν S).mean_mono (fun x => (T x).mean_difference (W x) hh)
  rw [micro_mean] at he
  exact he

theorem Calibrated.stable (h : Calibrated ν R a K L) (hk : 0 < K)
    (hs : S ⊆ Annulus.core R a) (T W : Pattern S → Law A) {H : A → ℝ}
    (hh : ∀ i, |H i| ≤ 1) (hc : c ≤ L (output T H))
    (he : (microscopic ν S).mean (fun x => (T x).distance (W x)) ≤ c / (2*K)) :
    c/2 ≤ L (output W H) ∧ L (output W H) ≤ K := by
  constructor
  · have hb := (abs_le.mp (h.change hk hs T W hh)).1
    have hd := (le_div_iff₀ (by positivity : 0 < 2*K)).mp he
    linarith only [hc,hb,hd]
  · exact h.upper hk ((output_local W H).mono hs) (fun σ => Law.abs_mean_bound _ hh)

/-- The score can ignore the other labels. Only support of the odd bit
is needed to identify its value on the unperturbed pattern rule. -/
theorem output_together (F : Sensor A) (G : Sensor Bool)
    (hG : G.Supported ν p a S) :
    output ((F.together G).rule ν p a S) (fun x => score x.2) =
      (fun σ => (G.read (normalizedMagnetization ν p a σ)).mean score) := by
  funext σ
  change ((F.rule ν p a S (readPattern S σ)).pair (G.rule ν p a S (readPattern S σ))).mean
    (fun x => score x.2) = _
  rw [Law.pair_mean, G.rule_eq ν p hG]
  exact (F.rule ν p a S (readPattern S σ)).mean_const
    ((G.read (normalizedMagnetization ν p a σ)).mean score)

theorem stable_together {G : Sensor Bool} (h : Calibrated ν R a K L)
    (hk : 0 < K) (hs : S ⊆ Annulus.core R a) (hG : G.Supported ν p a S)
    (hc : c ≤ L (fun σ => (G.read (normalizedMagnetization ν p a σ)).mean score))
    (F : Sensor A) (W : Pattern S → Law (A × Bool))
    (he : (microscopic ν S).mean
      (fun x => ((F.together G).rule ν p a S x).distance (W x)) ≤ c / (2*K)) :
    c/2 ≤ L (output W (fun x => score x.2)) ∧ L (output W (fun x => score x.2)) ≤ K := by
  refine h.stable hk hs ((F.together G).rule ν p a S) W
    (fun _ => (score_abs _).le) ?_ he
  rw [output_together F G hG]
  exact hc

end UniqueCFT.Report.Response
end
