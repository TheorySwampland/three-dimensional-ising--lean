module

public import StressTensor.IsingIII.EvenCurrent.Partition.Point
import Mathlib.Tactic.Linarith

/-! The global cutoff can enclose any finite magnetic configuration.
Subtracting the local cutoffs leaves a compact test supported away
from all magnetic balls. Conservation identifies the outer flux with
the sum of the fluxes around the individual points. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.RadialSpin
open StressTensor.IsingIII.RadialSpin.Odd (insertAt)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {χ : RealTest} {u : Space μ}
    {k : ℕ} {y : Config 2 k} {R s : ℝ}

private theorem compact_family_sum (f : Fin k → RealTest)
    (hc : ∀ i, HasCompactSupport ⇑(f i)) (I : Finset (Fin k)) :
    HasCompactSupport ⇑(∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact HasCompactSupport.zero
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hc i).add ih

variable {B M : ℝ}

private theorem remainder_far (hχ : Odd.Cutoff χ) (hR : 0 < R)
    (hg : ∀ i j, i ≠ j → 4 * R < radius (y i - y j))
    (hB : ∀ i, radius (y i) + R ≤ B) (hM : 0 < M) (hBM : 16 * B < M)
    {x : Point 2} (hx : x ∈ tsupport ⇑(Odd.rescale χ 0 M hχ.compact hM -
      ∑ i, Odd.rescale χ (y i) R hχ.compact hR)) (i : Fin k) :
    R / 8 < radius (x - y i) := by
  by_contra! hh
  have h₁ : radius (x - 0) ≤ M / 8 := by
    have ht := radius_triangle x (y i) 0
    rw [sub_zero, sub_zero] at ht
    rw [sub_zero]
    linarith only [hh, hR, ht, hB i, hBM, hM]
  have hz : ∀ᶠ z in 𝓝 x, ∀ j, Odd.rescale χ (y j) R hχ.compact hR z =
      if j = i then 1 else 0 := by
    refine eventually_all.mpr fun j => ?_
    by_cases he : j = i
    · subst j
      simp only [ite_true]
      exact hχ.rescale_one (y i) hR hh
    simp only [ite_eq_right he]
    apply hχ.rescale_zero (y j) hR
    have hd := radius_triangle (y i) x (y j)
    rw [radius_sub (y i) x] at hd
    linarith only [hg i j (Ne.symm he), hd, hR, hh]
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [hχ.rescale_one 0 hM h₁, hz] with z he he'
  rw [sub_apply, sum_apply, he]
  simp [he']

/-- The sum of the local fluxes equals the outer flux at every
sufficiently large cutoff radius. -/
theorem magnetic_flux_sum (hχ : Odd.Cutoff χ) (hu : Mode hcf.1 Δ u) (hR : 0 < R)
    (hg : ∀ i j, i ≠ j → 4 * R < radius (y i - y j))
    (hs : 0 < s) (hsR : s ≤ R / 1024)
    (hB : ∀ i, radius (y i) + R ≤ B) (hM : 0 < M) (hBM : 16 * B < M)
    {G : Ambient μ} (hG : ∀ U, G ∈ localSpace μ U)
    {d : ℝ} {J : Odd.Field μ} (hJ : Odd.Conserved hμ hcf.1 d J) (j : Fin 3) :
    (∑ i, Odd.moment hμ hcf.1 d J s (Odd.rescale χ (y i) R hχ.compact hR)
      (Odd.Density.magneticProduct hμ hcf.1 u hu y s) G (fun _ => 1) j) =
    Odd.moment hμ hcf.1 d J s (Odd.rescale χ 0 M hχ.compact hM)
      (Odd.Density.magneticProduct hμ hcf.1 u hu y s) G (fun _ => 1) j := by
  let f := fun i => Odd.rescale χ (y i) R hχ.compact hR
  have hf (i) : HasCompactSupport ⇑(f i) := Odd.rescale_compact (y i) hχ.compact hR
  have hsum := compact_family_sum f hf Finset.univ
  have houter := Odd.rescale_compact 0 hχ.compact hM
  have hlocal : ∀ x ∈ tsupport ⇑(Odd.rescale χ 0 M hχ.compact hM - ∑ i, f i),
      Odd.Density.magneticProduct hμ hcf.1 u hu y s ∈ localSpace μ (outsideAt x (2*s)) := by
    intro x hx
    refine Odd.Density.magneticProduct_local hμ hcf.1 hu hs fun i => separated_ball ?_
    have hd := remainder_far hχ hR hg hB hM hBM hx i
    linarith only [hR, hsR, hd]
  have hz := Odd.moment_zero hμ hcf hJ hs
    (χ := Odd.rescale χ 0 M hχ.compact hM - ∑ i, f i) (houter.sub hsum)
    (Odd.Density.magneticProduct_bounded hμ hcf.1 hu y s) hlocal
    (fun _ _ => hG _) j
  rw [Odd.moment_sub hμ hcf.1 hJ.mode s houter hsum _ _ continuous_const,
    Odd.moment_sum hμ hcf.1 hJ.mode s Finset.univ f (fun i _ => hf i) _ _ continuous_const] at hz
  exact (sub_eq_zero.mp hz).symm

end StressTensor.IsingIII.EvenCurrent
end
