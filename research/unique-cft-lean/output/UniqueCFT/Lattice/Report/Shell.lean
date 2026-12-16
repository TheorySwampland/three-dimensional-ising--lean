module

public import UniqueCFT.Lattice.Report.Observed

/-! Conditional independence errors for randomized observations on
actual spins. The two shell instruments may have arbitrary supports,
and use independent random numbers given the spin configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Instrument

open MeasureTheory QFTModel.Ising3D
open Entropy (Pattern cylinder)
open scoped Classical

variable {U V : Type*} [Fintype U] [Fintype V]
  (ν : CriticalState) (P : Instrument U) (Q : Instrument V)
  {s t : Finset Site}

def jointPattern (u : U) (x : Pattern s) : ℝ :=
  ∫ σ in cylinder x, (P.kernel σ).mass u ∂ν.val.toMeasure

def between (x : Pattern s) (u : U) (y : Pattern t) : ℝ :=
  ∫ σ in cylinder x ∩ cylinder y, (P.kernel σ).mass u ∂ν.val.toMeasure

def withPattern (y : Pattern t) (v : V) (u : U) : ℝ :=
  (P.together Q).jointPattern ν (u, v) y

theorem sum_between (x : Pattern s) (y : Pattern t) :
    ∑ u, P.between ν x u y = weighted (microscopic ν s) (microscopic ν t)
      (Report.kernel ν s t) x y := by
  rw [kernel_weighted]
  unfold between
  rw [← integral_finsetSum Finset.univ
    (fun u _ => ((P.locality u).integrable ν.val).integrableOn)]
  simp only [Law.total, setIntegral_const, smul_eq_mul, mul_one]
  rfl

theorem sum_withPattern (y : Pattern t) (u : U) :
    ∑ v, withPattern ν P Q y v u = P.jointPattern ν u y := by
  unfold withPattern jointPattern
  rw [← integral_finsetSum Finset.univ
    (fun v _ => (((P.together Q).locality (u, v)).integrable ν.val).integrableOn)]
  simp only [together, Law.pair, ← Finset.mul_sum, Law.total, mul_one]

theorem posterior_given (u : U) (x : Pattern s) :
    ((microscopic ν s).posterior (P.given ν s) u).mass x =
      P.jointPattern ν u x / (P.law ν.val).mass u := by
  rw [Law.posterior_mass, given_mass, bind_given]
  rfl

/-- Error for the two spin records given the first report. -/
def spinDefect (s t : Finset Site) : ℝ :=
  defect (P.between ν) ((microscopic ν s).posterior (P.given ν s))
    (P.jointPattern ν (s := t))

/-- Error for the outer spin record and the first report given the second. -/
def reportDefect (t : Finset Site) : ℝ :=
  defect (withPattern ν P Q) ((microscopic ν t).posterior (Q.given ν t))
    (fun v u => ((P.together Q).law ν.val).mass (u, v))

theorem spinDefect_eq (s t : Finset Site) :
    spinDefect ν P s t = ∑ x : Pattern s, ∑ y : Pattern t, ∑ u,
      |P.between ν x u y - P.jointPattern ν u x / (P.law ν.val).mass u *
        P.jointPattern ν u y| := by
  simp only [spinDefect, defect, posterior_given]

theorem reportDefect_eq (t : Finset Site) :
    reportDefect ν P Q t = ∑ y : Pattern t, ∑ u, ∑ v,
      |withPattern ν P Q y v u - Q.jointPattern ν v y / (Q.law ν.val).mass v *
        ((P.together Q).law ν.val).mass (u, v)| := by
  simp only [reportDefect, defect, posterior_given]

/-- Reconstruction of the spin density from two additional independent
projections requires only these two defects on the original state. -/
theorem shell_reconstruction (s t : Finset Site) :
    ((microscopic ν s).pair (microscopic ν t)).mean
        (fun z => |Report.kernel ν s t z -
          (separate (P.given ν s) (Q.given ν t) z).mean (observedDensity ν P Q)|) ≤
      spinDefect ν P s t + reportDefect ν P Q t := by
  have h := reconstruction_bound (microscopic ν s) (microscopic ν t)
    (P.given ν s) (Q.given ν t) (Report.kernel ν s t) (observedDensity ν P Q)
    (P.jointPattern ν) (P.between ν) (withPattern ν P Q)
    (sum_between ν P) (sum_withPattern ν P Q)
  rw [bind_given, bind_given, observed_weighted] at h
  exact h

end UniqueCFT.Report.Instrument
end
