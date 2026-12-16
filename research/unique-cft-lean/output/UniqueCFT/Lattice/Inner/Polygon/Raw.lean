module

public import UniqueCFT.Lattice.Inner.Polygon.Physical

/-! Direct form of the small-tip input in the unsmoothed physical
profiles. All changes of integration order are justified on the
critical plane before invoking any estimate on polygons. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

variable {ν : CriticalState} {α p γ A K ρ : ℝ} {n₀ : ℕ}

/-- A fixed fraction of the outer angle, measured in radians, suffices.
The moment inside the time average is the pointwise slope moment. -/
theorem PolygonTip.of_integral (hα : 0 < α) (hγ : 0 < γ) (hρ : ρ ≤ π/2)
    (h : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ n : ℕ, n₀ ≤ n → v ^ (-(8:ℝ)) ≤ (n:ℝ) →
      ∀ σ ∈ Ioo (0:ℝ) (ρ/n), ∀ t,
        smooth α (fun s => ∫ θ in Ioo 0 σ, fullProfile (planeEntropy ν) (exp s) θ -
          capProfile (planeEntropy ν) (exp s) v θ) t ≤
          K * ((n:ℝ) ^ (-(1/2:ℝ)) + σ * (n:ℝ) ^ A) *
            (1 + smooth α (rawPolygonMoment ν γ) t + baseReading ν α p t)) :
    PolygonTip ν α p γ A K ρ n₀ := by
  intro v hv n hn hl σ hσ t
  have hn' : 1 ≤ (n : ℝ) := by
    refine le_trans ?_ hl
    simpa only [rpow_zero] using
      rpow_le_rpow_of_exponent_ge hv.1 hv.2 (by norm_num : -(8:ℝ) ≤ 0)
  have hu : σ ≤ π/2 := hσ.2.le.trans ((div_le_iff₀
    (zero_lt_one.trans_le hn')).mpr (hρ.trans (le_mul_of_one_le_right
      (half_pos pi_pos).le hn')))
  rw [tipMean_eq ν hu, ← rawPolygonMoment_smooth ν hα hγ]
  exact h v hv n hn hl σ hσ t

end UniqueCFT.Selection.FiniteArm
end
