module

public import UniqueCFT.Conformal.Magnetic.HeatDerivative
public import UniqueCFT.Conformal.Magnetic.HeatPivot

/-! The standard positive-radius family as a function on the real line.
Only positive arguments enter the limits. The extension at nonpositive
arguments fixes the window at radius one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum
open scoped Topology

def positiveRadius (h : ℝ) := if 0 < h then h else 1

theorem positiveRadius_pos (h : ℝ) : 0 < positiveRadius h := by
  unfold positiveRadius
  split <;> first | assumption | exact zero_lt_one

theorem positiveRadius_limit : Tendsto positiveRadius (𝓝[>] 0) (𝓝 0) := by
  refine (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact (ite_eq_left hh).symm

def standardWindow (h : ℝ) := standardTrial (positiveRadius h) (positiveRadius_pos h)

theorem standardWindow_eq {h : ℝ} (hh : 0 < h) : standardWindow h = standardTrial h hh := by
  unfold standardWindow
  congr 1
  exact ite_eq_left hh

theorem standardWindow_unit (h : ℝ) : UnitTrial (standardWindow h) (positiveRadius h) :=
  standardTrial_unit _ _

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R) {t h : ℝ}

def standardVector (h : ℝ) := magneticVector P hμ hK hR (standardWindow h)

theorem standardVector_eq (hh : 0 < h) :
    standardVector P hμ hK hR h = magneticVector P hμ hK hR (standardTrial h hh) := by
  rw [standardVector, standardWindow_eq hh]

theorem standardVector_limit (ht : 0 < t) :
    Tendsto (fun h => (timeHeat R).T t (standardVector P hμ hK hR h))
      (𝓝[>] 0) (𝓝 (heatPoint P hμ hK hR t)) :=
  heatPoint_limit P hμ hK hR ht standardWindow_unit positiveRadius_limit

theorem standardVector_energy_limit (ht : 0 < t) (v : Point 2) :
    Tendsto (fun h => energy (GNS.timeGroup R v)
      ((timeHeat R).T t (standardVector P hμ hK hR h)))
      (𝓝[>] 0) (𝓝 (energy (GNS.timeGroup R v) (heatPoint P hμ hK hR t))) :=
  heatPoint_energy_limit P hμ hK hR ht v standardWindow_unit positiveRadius_limit

theorem standardVector_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h →
      ‖standardVector P hμ hK hR h‖ ≤ C * Real.sqrt (radial K h) := by
  obtain ⟨C,hC,hb⟩ := P.standardTrial_bound hμ hK
  refine ⟨C,hC,?_⟩
  intro h hh
  rw [standardVector_eq P hμ hK hR hh, magneticVector_norm]
  exact hb h hh

theorem standardVector_power :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ‖standardVector P hμ hK hR h‖ ≤ C * h^(-(3/4 : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := P.absolute_bound_radial hμ hK
  refine ⟨C,hC,?_⟩
  intro h hh hh'
  rw [standardVector_eq P hμ hK hR hh, magneticVector_norm]
  refine (hb (standardTrial_placed h hh) hh').trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add hh, Real.rpow_two, ← mul_assoc,
    mul_assoc C, div_mul_cancel₀ _ (by positivity), mul_one]

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
