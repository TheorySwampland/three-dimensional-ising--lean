module

public import UniqueCFT.Conformal.Radial.ProductExchange
import Mathlib.Tactic.Linarith

/-! Independence of all small radii in the simultaneous scalar
insertion. The maximum of the two proposed radii at a fixed center
still separates both choices at every other center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

theorem separated_ball {x y : Point 2} {r s : ℝ} (h : r+s ≤ radius (x-y)) :
    insideAt y s ⊆ outsideAt x r := by
  intro z hz
  have ht := radius_triangle x z y
  rw [radius_sub x z] at ht
  change radius (z-y) < s at hz
  change r < radius (z-x)
  linarith only [h,ht,hz]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : Rigidity.Profile.Config ι} {r s : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem AdmissibleRadii.cross (hr : AdmissibleRadii x r) (hs : AdmissibleRadii x s)
    {i j : ι} (h : i ≠ j) :
    r i + s j ≤ radius (Rigidity.Profile.place x i - Rigidity.Profile.place x j) := by
  have h' := (hs j).2 i h.symm
  rw [radius_sub] at h'
  linarith only [(hr i).2 j h,h']

theorem primaryProduct_change (u : ι → scalarLevel hμ hcf)
    (hr : AdmissibleRadii x r) (hs : AdmissibleRadii x s) :
    primaryProduct hμ hcf x u r = primaryProduct hμ hcf x u s := by
  refine integralProduct_exchange (U := fun i => outsideAt (Rigidity.Profile.place x i) (max (r i) (s i)))
    (fun _ => primaryState_bounded _ _ _ _ _) (fun _ => primaryState_bounded _ _ _ _ _)
    ?_ ?_ ?_
  · intro i j h
    have hh := max_le (hr.cross hr h) (hs.cross hr h)
    rw [max_add_add_right] at hh
    exact localSpace_mono μ (separated_ball hh)
      (primaryState_inside hμ hcf _ _ (hr j).1)
  · intro i j h
    have hh := max_le (hr.cross hs h) (hs.cross hs h)
    rw [max_add_add_right] at hh
    exact localSpace_mono μ (separated_ball hh)
      (primaryState_inside hμ hcf _ _ (hs j).1)
  exact fun i _ h => primaryState_pair hμ hcf (u i) (hr i).1 (hs i).1 h

variable [Nontrivial ι]

theorem primaryProduct_eq (u : ι → scalarLevel hμ hcf)
    (hx : x ∈ (Rigidity.Profile.separation ι).region) (hr : AdmissibleRadii x r) :
    primaryProduct hμ hcf x u r = primaryValue hμ hcf x u :=
  primaryProduct_change hμ hcf u hr (admissible_default hx)

end UniqueCFT.Radial
end
