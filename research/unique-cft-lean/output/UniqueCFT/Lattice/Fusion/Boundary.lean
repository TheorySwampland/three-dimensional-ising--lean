module

public import UniqueCFT.Lattice.Fusion.Split
public import UniqueCFT.Lattice.SignedPivot.Applied

/-! Verification of the normalized profile in a finite box with both probes.
The left leg needs only a uniform upper bound. The right leg varies little
across all intermediate shells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D (NormalizationTest RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit hiding RealTest
open IsingI.BoxHit (density)
open Mixing Filter

variable {ν : CriticalState} {n m D N L : ℕ} {C K η δ τ : ℝ} {f g : RealTest}

theorem LegBounds.profile (l : LegBounds ν n m D N C η) (p : NormalizationTest)
    (hf : WindowTest 2 3 f) (hg : WindowTest (1/2) 1 g) (h : Tolerance C K η δ τ)
    (hs : ∑ x, boxDose ν p n f L x ≤ C / Real.sqrt (density ν n))
    (ht : ∑ y, boxDose ν p m g L y ≤ C / Real.sqrt (density ν m))
    (ha : EndControl (shellFamily n D N) (innerBox ν p hf hg n m L)
      (outerBox ν p hf hg n m L) (innerReading ν p n f) (outerReading ν p m g) K τ L) :
    Profile (shellFamily n D N) (innerBox ν p hf hg n m L)
      (outerBox ν p hf hg n m L) (middleBox ν p hf hg n m L) K δ := by
  have he : η ≤ 1 := h.small.trans (by norm_num)
  have hm (i j : Fin N) (z : Site) (hz : z ∈ shellFamily n D N i)
      (w : Site) (hw : w ∈ shellFamily n D N j) :
      middleBox ν p hf hg n m L z w ≤
        spinCorrelation ν (w-z) / spinCorrelation ν w + (10*C^3)^2 * η :=
    l.middle p hf hg h.size he hs ht i z hz (ha.site i z hz) j w hw (ha.site j w hw)
  obtain ⟨ht₀, _, hsmall, hlarge⟩ := h.errors
  have hδ : η + (10*C^3)^2 * η ≤ δ := hsmall.trans (by linarith only [ht₀, h.gap])
  refine ⟨l.nonempty, ha.left, ha.right, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ z w _ _
    exact div_nonneg ((twoProbe ν p hf hg n m L).corr_nonneg _ _ _) (spin_pos ν w).le
  · intro i
    exact (avg₂_le_of_le_add (l.nonempty i) (hm i i)).trans
      ((add_le_add (l.diagonal_average i) le_rfl).trans hlarge)
  · intro i j hij z hz w hw
    refine (hm i j z hz w hw).trans ?_
    linarith only [l.forward i j hij z hz w hw, hδ]
  · intro i j hij z hz w hw
    exact (hm j i w hw z hz).trans ((add_le_add (l.reverse i j hij z hz w hw) le_rfl).trans hδ)
  · intro i j _ z hz w hw
    linarith only [(abs_le.mp (ha.split.right j w hw)).2,
      (abs_le.mp (ha.split.right i z hz)).1, h.gap]

theorem LegBounds.approx_box (l : LegBounds ν n m D N C η) (p : NormalizationTest)
    (hf : WindowTest 2 3 f) (hg : WindowTest (1/2) 1 g) (h : Tolerance C K η δ τ)
    (hN : 0 < N) {ε : ℝ} (hr : ReadingAccurate N K δ ε)
    (hs : ∀ L, ∑ x, boxDose ν p n f L x ≤ C / Real.sqrt (density ν n))
    (ht : ∀ L, ∑ y, boxDose ν p m g L y ≤ C / Real.sqrt (density ν m))
    (ho : ∀ i : Fin N, ∀ z ∈ evenShell (shellRadius n D i),
      |sinhLeg ν p m g z / Real.sqrt (density ν m) - sinhLeg ν p m g 0 /
        Real.sqrt (density ν m)| ≤ C * η) :
    ∀ᶠ L : ℕ in atTop,
      |innerMean ν p n D N f| ≤ K ∧ |outerReading ν p m g| ≤ K ∧
      |Real.sqrt (density ν n) / Real.sqrt (density ν m) *
        (twoProbe ν p hf hg n m L).corr Finset.univ (.inr false) (.inr true) -
        innerMean ν p n D N f * outerReading ν p m g| ≤ ε + 2*K*τ := by
  have he : η ≤ 1 := h.small.trans (by norm_num)
  filter_upwards [l.applied p hf hg h.size h.positive he h.linear h.quadratic h.tight hr hs ht,
    l.ends p hf hg h hN hs ht ho] with L hL ha
  have hb := l.profile p hf hg h (hs L) (ht L) ha
  have hf' : Factors (twoProbe ν p hf hg n m L) Finset.univ (.inr false) (.inr true)
      (Real.sqrt (density ν n)) (Real.sqrt (density ν m)) (shellFamily n D N)
      (fun i => .inl (atSite L i)) (spinCorrelation ν) K δ := by
    simp only [Factors, RandomCurrent.Graph.corrIn, Finset.mem_univ, and_self, ite_true]
    exact hb
  exact ⟨leftMean_le hN l.nonempty ha.split.bound, ha.split.outer,
    (abs_sub_le _ _ _).trans (add_le_add (hL hf') (hb.approx ha.split hN))⟩

end UniqueCFT.Fusion

end
