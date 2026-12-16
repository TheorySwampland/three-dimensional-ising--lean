module

public import UniqueCFT.Selection.Loop.Splice.Mean
public import UniqueCFT.Selection.Loop.Splice.Domination
public import UniqueCFT.Lattice.Loop.Splice.Short
public import UniqueCFT.Lattice.Loop.Splice.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The short contact estimate is used at each physical radius and
aperture separately. The extracted arm bound provides domination
throughout the joint experiment, with the lattice limit taken first. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Splice

open Set Real MeasureTheory Filter Entropy Entropy.Sweep AngularProbe
open Entropy.Sweep.Splice Inner.Saturation QFTModel.Ising3D
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {Q : AngularProbe P Ω}
    {t : ℕ → ℝ} {q : ℝ → ℝ → ℝ} {ν : CriticalState} {i : ℕ} {ε D : ℝ}

def factor (Q : AngularProbe P Ω) (D : ℝ) :=
  D * ((testLaw Q).real univ * 393216 + 1)

theorem test_bound (h : LoopData P (planeEntropy ν) (log 2)) (hl : Q.localRadii)
    (hD : 0 ≤ D) (hd : Density Q D) (he : 0 < ε)
    (hi : P.scale i ≤ threshold) (ht : ∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν t q r)
    (hs : ∀ β ∈ Icc (P.scale i/4) (P.scale i), Estimate ν t ε (1024*β)) :
    ∀ᶠ n in atTop, (∫ z, Q.upperPrice (planeEntropy ν) t (i,n) z ∂Q.law t (i,n)) ≤
      factor Q D * ε := by
  have hh : P.scale i ∈ Ioc (0:ℝ) (1/1048576) :=
    ⟨(P.admissible i).1,hi.trans (by unfold threshold; norm_num)⟩
  obtain ⟨C,_,hc⟩ := fixed_band ht hh
  let F := fun n => cost Q (planeEntropy ν) i (t n)
  have hm : ∀ n, Measurable (F n) := fun n => cost_measurable Q h.entropy.site i (t n)
  have hp : ∀ n x, 0 ≤ F n x := fun n => cost_nonneg Q _ _ (t n)
  have hu : ∀ᶠ n in atTop, ∀ᵐ x ∂testLaw Q, F n x ≤ C := by
    filter_upwards [hc] with n hn
    exact (testLaw_range Q).mono fun x hx => hn _ (angle_range Q i x.2) _ hx
  have hx : ∀ᵐ x ∂testLaw Q, ∀ᶠ n in atTop, F n x ≤ 393216*ε := by
    filter_upwards [testLaw_range Q] with x hx
    have ha := angle_range Q i x.2
    exact Estimate.slice ⟨angle_pos Q i x.2,ha.2.trans hi⟩ hx (hs _ ha)
  filter_upwards [eventual_integral hm hp hu (by positivity) hx he] with n hn
  exact (mean_le h (planeExteriorDecay ν) hl hD hd (ij := (i,n)) (t := t) hn.1).trans
    ((mul_le_mul_of_nonneg_left hn.2 hD).trans_eq (by rw [factor]; ring))

end UniqueCFT.Selection.Loop.Splice
end
