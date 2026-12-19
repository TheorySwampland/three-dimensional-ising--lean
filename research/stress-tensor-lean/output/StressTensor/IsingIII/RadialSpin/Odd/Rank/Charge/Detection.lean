module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Contract.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Bracket.Map
public import StressTensor.IsingIII.RadialSpin.Odd.Charge.State

/-! Tensor identities are detected one real matrix coefficient at a
time. Covariance is tested by rotating the exterior vector together
with all free indices. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {n : ℕ} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {Q : Index n → Space μ}

def reading (Q : Index n → Space μ) (x : Space μ) (v : Index n) : ℝ :=
  ⟪x, Q v⟫

theorem reading_eq {f : Ambient μ → Index n → ℝ}
    (hr : ∀ v, Records (Q v) (fun G => f G v)) (x : Space μ) :
    reading Q x = f x.val := by
  funext v
  exact (real_inner_comm _ _).trans ((hr v).inner x)

theorem symmetric_of_reading (hs : ∀ x, Symmetric (reading Q x)) : Symmetric Q := by
  intro v σ
  exact ext_inner_left ℝ fun x => hs x v σ

theorem tracefree_of_reading (ht : ∀ x, Tracefree (reading Q x)) : Tracefree Q := by
  intro v k l hkl
  apply ext_inner_left ℝ
  intro x
  rw [inner_sum, inner_zero_right]
  exact ht x v k l hkl

theorem covariant_of_reading (hr : ∀ i j : Fin 3, i < j → ∀ t x v,
    rotate i j t (reading Q (turn hμ i j t x)) v = reading Q x v) :
    Covariant hμ Q := by
  intro i j hij t v
  apply ext_inner_left ℝ
  intro y
  let x := turn hμ i j (-t) y
  have he : turn hμ i j t x = y := by
    rw [show x = _ from rfl, ← turn_add hμ hij.ne, add_neg_cancel, turn_zero]
  rw [← he, LinearIsometry.inner_map_map]
  have hh := rotate_map (innerSL ℝ (turn hμ i j t x)).toLinearMap i j t Q v
  exact (hr i j hij t x v).symm.trans hh.symm

theorem casimir_of_reading {c : ℝ} (hc : ∀ x v, casimir (reading Q x) v = c • reading Q x v)
    (v : Index n) : casimir Q v = c • Q v := by
  apply ext_inner_left ℝ
  intro x
  let L := (innerSL ℝ x).toLinearMap
  change L (casimir Q v) = L (c • Q v)
  simp only [casimir, map_sub, map_neg, action_map, map_smul]
  exact hc x v

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
