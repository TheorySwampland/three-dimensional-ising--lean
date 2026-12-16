module

public import UniqueCFT.Selection.Loop.Join.Mean
public import UniqueCFT.Selection.Loop.Splice.Domination
public import UniqueCFT.Lattice.Repair.Join.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint testing of an individual signed contact. No rate of
convergence is used for the charge of the two shrinking wings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Join

open Set Real MeasureTheory Filter Entropy Entropy.Repair Entropy.Repair.Join
open Entropy.Sweep.Inner.Saturation Entropy.Sweep.Splice QFTModel.Ising3D
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {Q : AngularProbe P Ω}
    {t : ℕ → ℝ} {q : ℝ → ℝ → ℝ} {ν : CriticalState} {i : ℕ} {ε D c : ℝ}
    {j : Link} {a : RepairAperture P}

def factor (Q : AngularProbe P Ω) (D c : ℝ) :=
  D * ((Splice.testLaw Q).real univ * (6291456*c) + 1)

theorem test_bound (hl : Q.localRadii)
    (hD : 0 ≤ D) (hd : Splice.Density Q D) (he : 0 < ε)
    (hi : P.scale i ≤ threshold) (ht : ∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν t q r)
    (hs : ∀ β ∈ Icc (P.scale i/4) (P.scale i), Estimate ν t ε (1024*β))
    (hc : 0 ≤ c) (ha : a.angle i = c*P.scale i)
    (hj : ∀ β ∈ Icc (P.scale i/4) (P.scale i), j.Trapped (c*P.scale i) β) :
    ∀ᶠ n in atTop, (∫ z, price j Q (planeEntropy ν) a t (i,n) z ∂Q.law t (i,n)) ≤
      factor Q D c * ε := by
  have hh : P.scale i ∈ Ioc (0:ℝ) (1/1048576) :=
    ⟨(P.admissible i).1,hi.trans (by unfold threshold; norm_num)⟩
  obtain ⟨C,_,hC⟩ := Link.fixed_band ht hh hc hj
  let F := fun n => average j Q (planeEntropy ν) a i (t n)
  have hm : ∀ n, Measurable (F n) :=
    fun n => average_measurable j (planeEntropy_siteBound ν) Q a i (t n)
  have hp : ∀ n x, 0 ≤ F n x := fun _ _ => j.slice_nonneg _ _ (a.tiny i).pos.le _ _
  have hu : ∀ᶠ n in atTop, ∀ᵐ x ∂Splice.testLaw Q, F n x ≤ C := by
    filter_upwards [hC] with n hn
    filter_upwards [Splice.testLaw_range Q] with x hx
    unfold F average
    rw [ha]
    exact hn _ (Splice.angle_range Q i x.2) _ hx
  have hx : ∀ᵐ x ∂Splice.testLaw Q, ∀ᶠ n in atTop, F n x ≤ 6291456*c*ε := by
    filter_upwards [Splice.testLaw_range Q] with x hx
    have hb := Splice.angle_range Q i x.2
    unfold F average
    rw [ha]
    exact Link.Trapped.short (hj _ hb) hc ⟨hh.1,hi⟩ hb hx (hs _ hb)
  filter_upwards [Splice.eventual_integral hm hp hu (by positivity) hx he] with n hn
  exact (mean_le j (planeEntropy_siteBound ν) hl hD hd (ij := (i,n)) (t := t)
    (a := a) hn.1).trans ((mul_le_mul_of_nonneg_left hn.2 hD).trans_eq (by rw [factor]; ring))

end UniqueCFT.Selection.Loop.Join
end
