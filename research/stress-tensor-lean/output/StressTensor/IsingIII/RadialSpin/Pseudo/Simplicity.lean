module

public import StressTensor.IsingIII.RadialSpin.Pseudo.Projection
public import StressTensor.IsingIII.RadialSpin.Pseudo.Strict
import StressTensor.Cone.Nonzero

/-! The two sides of the sphere supply nonzero primal and dual points
whenever the third level is nonzero. Strict pairing forces this entire
level onto the ordinary shear line. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open UniqueCFT.Radial UniqueCFT.Transfer
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ η : FieldLaw}
    {Δ : ℝ} {z : ℝ → NormalizationFactor} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {x y : Space μ}

private theorem primal (r : Realization ν p b μ) (hx : Third hμ hcf x) (hn : x ≠ 0) :
    ∃ u ∈ sectionCone hμ hcf r, u ≠ 0 := by
  obtain ⟨v, hv, hp, he⟩ := interior_point hμ r hcf hx.1 hn
  refine ⟨_, projects hμ hcf r v hv hp, ?_⟩
  intro hz
  apply he
  rw [← component_self hcf.1 hx.2, component_inner, hz, inner_zero_right]

private theorem dual (r : Realization ν p b μ) (hx : Third hμ hcf x) (hn : x ≠ 0) :
    ∃ v, Third hμ hcf v ∧ Cone.Dual (sectionCone hμ hcf r) v ∧ v ≠ 0 := by
  obtain ⟨w, hw, he, ht, hc⟩ := exterior_word hμ r Δ hn
  let v := component hcf.1 3 (shell hcf.1 1 w)
  have hp (u : Space μ) (hu : Third hμ hcf u) : ⟪u, v⟫ = ⟪u.val, w⟫ := by
    rw [show v = _ from rfl, ← component_inner, component_self _ hu.2,
      Cone.unit_shell, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  refine ⟨v, (of_character (hc hx.1) hcf.1).third hcf, ?_, ?_⟩
  · intro u hu
    rw [hp u hu.1]
    exact hu.2 w hw ht
  intro hv
  exact he (by rw [← hp x hx, hv, inner_zero_right])

variable (h : IsMagneticCFTLimit ν z η R Δ)

include h

/-- Orthogonal vectors at energy three with only the two required odd
mirror signs cannot both be nonzero. -/
theorem simple (hx : Third hμ hcf x) (hy : Third hμ hcf y)
    (hn : x ≠ 0) (ho : ⟪x, y⟫ = 0) : y = 0 := by
  obtain ⟨_, r, hr⟩ := strict hμ hcf h
  have hs := hr (projects hμ hcf r)
  obtain ⟨u, hu, hu'⟩ := primal hμ hcf r hx hn
  obtain ⟨v, hv, hd, hv'⟩ := dual hμ hcf r hx hn
  have hc := cut hμ hcf r
  exact hc.simple hs ⟨v, hc.common hs hu hu' hv hd hv', hd, hv'⟩ hx hy hn ho

theorem identify (hx : Third hμ hcf x) (hy : Third hμ hcf y) (hn : x ≠ 0) :
    y = (⟪x, y⟫ / ⟪x, x⟫) • x := by
  obtain ⟨_, _, ⟨r⟩⟩ := exists_realization hμ
  have hc := cut hμ hcf r
  apply sub_eq_zero.mp
  refine simple hμ hcf h hx (hc.sub hy (hc.scalar hx _)) hn ?_
  rw [inner_sub_right, real_inner_smul_right x x _, div_mul_cancel₀ _ (inner_self_ne_zero.mpr hn),
    sub_self]

/-- The third mirror and the axis exchange act trivially on this level.
Neither reflection sign was needed to specify the level. -/
theorem sector (hx : Third hμ hcf x) : Shear.Sector hμ x := by
  by_cases hn : x = 0
  · rw [hn]
    exact (Cone.lowest_zero hμ hcf).1
  obtain ⟨_, _, ⟨r⟩⟩ := exists_realization hμ
  obtain ⟨u, hu, hu'⟩ := primal hμ hcf r hx hn
  obtain ⟨v, hv, hm, hv'⟩ := sector_mode hμ hu.1.1 hu.1.2 hu.2 hu'
  have hv₃ : Third hμ hcf v := ⟨⟨hv.even, hv.first, hv.second⟩, hm⟩
  rw [identify hμ hcf h hv₃ hx hv']
  exact hv.smul _

end StressTensor.IsingIII.RadialSpin.Pseudo
end
