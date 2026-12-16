module

public import UniqueCFT.Conformal.Radial.ProductPole
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Kelvin covariance of all separated products of scalar primaries.
Choose the starting radii small in both charts, so that even the
enlarged supports of the inverted variables are disjoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Rigidity.Profile (Config)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {ι : Type*}

def inverted (x : Config ι) : Config ι :=
  fun j => Kelvin.inv (Rigidity.Profile.place x j.1) j.2

theorem inverted_place (x : Config ι) (i : ι) :
    Rigidity.Profile.place (inverted x) i = Kelvin.inv (Rigidity.Profile.place x i) := rfl

variable [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem inverted_region {x : Config ι} (hx : x ∈ (Rigidity.Profile.separation ι).region) :
    inverted x ∈ (Rigidity.Profile.separation ι).region := by
  obtain ⟨i,j,hij,he⟩ := Rigidity.Profile.least_eq (inverted x)
  change 0 < Rigidity.Profile.least (inverted x)
  rw [he,inverted_place,inverted_place]
  apply dist_pos.mpr
  apply Kelvin.inv_bijective.1.ne
  exact dist_pos.mp (lt_of_lt_of_le hx
    ((Rigidity.Profile.le_separation_iff (x := x)).mp le_rfl i j hij))

theorem primaryValue_invert (x : Config ι) (u : ι → scalarLevel hμ hcf)
    (hx : x ∈ (Rigidity.Profile.separation ι).region)
    (hn : ∀ i, Rigidity.Profile.place x i ≠ 0) :
    primaryValue hμ hcf (inverted x) u =
      (∏ i, radius (Rigidity.Profile.place x i)^6) * primaryValue hμ hcf x u := by
  let y := Rigidity.Profile.place x
  let δ := (Rigidity.Profile.separation ι).val x
  let ε := (Rigidity.Profile.separation ι).val (inverted x)
  have hd : 0 < δ := hx
  have he : 0 < ε := inverted_region hx
  let r := fun i => min (radius (y i)/2) (min (δ/8) (sqLength (y i) * (ε/8)))
  let s := fun i => (sqLength (y i))⁻¹ * r i
  have hq (i) : 0 < sqLength (y i) := sqLength_pos (hn i)
  have hr (i) : 0 < r i :=
    lt_min (half_pos (radius_pos_of_ne _ (hn i)))
      (lt_min (by positivity) (mul_pos (hq i) (by positivity)))
  have hs (i) : 0 < s i := mul_pos (inv_pos.mpr (hq i)) (hr i)
  have ht (i) : r i ≤ radius (y i)/2 := min_le_left _ _
  have hr' (i) : r i ≤ δ/8 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hs' (i) : s i ≤ ε/8 :=
    (inv_mul_le_iff₀ (hq i)).mpr (le_trans (min_le_right _ _) (min_le_right _ _))
  have hra : AdmissibleRadii x r := by
    refine fun i => ⟨hr i,fun j hij => ?_⟩
    exact le_trans (show 2*r i ≤ δ by linarith only [hr' i,hd]) (radius_separation x i j hij)
  have hsa : AdmissibleRadii (inverted x) s := by
    refine fun i => ⟨hs i,fun j hij => ?_⟩
    exact le_trans (show 2*s i ≤ ε by linarith only [hs' i,he])
      (radius_separation (inverted x) i j hij)
  have cross (i j) (hij : i ≠ j) :
      2*s i + 2*s j ≤ radius (Kelvin.inv (y i) - Kelvin.inv (y j)) :=
    le_trans (show 2*s i + 2*s j ≤ ε by linarith only [hs' i,hs' j,he])
      (radius_separation (inverted x) i j hij)
  rw [← primaryProduct_eq hμ hcf u (inverted_region hx) hsa,← primaryProduct_eq hμ hcf u hx hra]
  obtain ⟨φ,hφ,hp,h⟩ := Kelvin.sample hμ hcf
  let b := fun i => radius (y i)^6
  let F := fun i => primaryState hμ hcf (y i) (u i) (r i)
  let f := fun i => b i • pull hp (F i)
  let g := fun i => primaryState hμ hcf (Kelvin.inv (y i)) (u i) (s i)
  have hh : integralProduct f = integralProduct g := by
    refine integralProduct_exchange (U := fun i => outsideAt (Kelvin.inv (y i)) (2*s i))
      (fun i => ((primaryState_bounded hμ hcf (y i) (u i) (r i)).pull hp).smul _)
      (fun i => primaryState_bounded hμ hcf _ _ _) ?_ ?_ ?_
    · intro i j hij
      exact localSpace_mono μ (separated_ball (cross i j hij))
        (inverted_inside hμ hcf hp h (hn j) (hr j) (ht j) (u j))
    · intro i j hij
      have hw : 2*s i + s j ≤ radius (Kelvin.inv (y i) - Kelvin.inv (y j)) := by
        linarith only [cross i j hij,hs j]
      exact localSpace_mono μ (separated_ball hw)
        (primaryState_inside hμ hcf _ _ (hs j))
    exact fun i _ hz => inverted_pair hμ hcf hp h hφ (hn i) (hr i) (ht i) (u i) hz
  refine hh.symm.trans ?_
  have hu := integralProduct_smul b (fun i => pull hp (F i))
  rw [integralProduct_pull] at hu
  exact hu

end UniqueCFT.Radial
end
