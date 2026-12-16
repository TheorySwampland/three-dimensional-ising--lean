module

public import UniqueCFT.Lattice.Fusion.Leg.Density
public import UniqueCFT.Lattice.Fusion.Leg.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One distance ratio suffices for every pair of legs in the shell
construction. This step fixes neither the number of shells nor the two
source scales. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit (density density_pos)

structure LegGap (ν : CriticalState) (L : ℕ) (ε : ℝ) : Prop where
  cube : DensityGap ν L ε
  start {u v : Site} : L * latticeRadius u ≤ latticeRadius v →
    |spinCorrelation ν (v-u) / spinCorrelation ν v - 1| ≤ ε
  reverse {u v : Site} : 0 < latticeRadius u → L * latticeRadius u ≤ latticeRadius v →
    spinCorrelation ν (u-v) / spinCorrelation ν u ≤ ε
  shift {m : ℕ} {u v : Site} : 0 < m → m ≤ 2*latticeRadius v →
    L * latticeRadius u ≤ latticeRadius v →
    |spinCorrelation ν (v-u) / density ν m - spinCorrelation ν v / density ν m| ≤ ε/2
  bound {m : ℕ} {u v : Site} : 0 < m → m ≤ 2*latticeRadius v →
    L * latticeRadius u ≤ latticeRadius v →
    spinCorrelation ν (v-u) / density ν m ≤ 432

theorem leg_gap (ν : CriticalState) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, LegGap ν L ε := by
  let δ := min 1 (ε/432)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε/432 := min_le_right _ _
  obtain ⟨A,hA⟩ := density_gap ν hε
  obtain ⟨B,_,hB⟩ := relative_leg ν hδ
  obtain ⟨D,_,hD⟩ := reverse_leg ν (show 0 < ε/2 by positivity)
  let L := max A (max B D)
  have ha : A ≤ L := le_max_left _ _
  have hb : B ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hd : D ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hr {u v : Site} (huv : L * latticeRadius u ≤ latticeRadius v) :
      |spinCorrelation ν (v-u) - spinCorrelation ν v| ≤ δ * spinCorrelation ν v :=
    hB _ _ ((Nat.mul_le_mul_right _ hb).trans huv)
  have h₂ {u v : Site} (huv : L * latticeRadius u ≤ latticeRadius v) :
      spinCorrelation ν (v-u) ≤ 2 * spinCorrelation ν v := by
    have h := (le_abs_self _).trans ((hr huv).trans
      (mul_le_mul_of_nonneg_right hδ₁ (spin_pos ν v).le))
    linarith only [h]
  refine ⟨L,⟨hA.pos.trans ha,?_,?_⟩,?_,?_,?_,?_⟩
  · intro n z hn hz
    exact hA.fromCube hn ((Nat.mul_le_mul_right _ ha).trans hz)
  · intro m z hm hz hzm
    exact hA.toCube hm hz ((Nat.mul_le_mul_right _ ha).trans hzm)
  · intro u v huv
    have hp := spin_pos ν v
    rw [div_sub_one hp.ne',abs_div,abs_of_pos hp]
    exact ((div_le_iff₀ hp).mpr (hr huv)).trans (by linarith only [hε,hδε])
  · intro u v hu huv
    rw [spin_swap ν v u]
    apply (div_le_iff₀ (spin_pos ν u)).mpr
    have h := hD u v hu ((Nat.mul_le_mul_right _ hd).trans huv)
    linarith only [h₂ huv,h]
  · intro m u v hm hv huv
    have hp := density_pos ν hm
    rw [← sub_div,abs_div,abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    refine (hr huv).trans ?_
    have h := mul_le_mul hδε (half_density ν hm hv) (spin_pos ν v).le (by positivity)
    exact h.trans_eq (by ring)
  · intro m u v hm hv huv
    apply (div_le_iff₀ (density_pos ν hm)).mpr
    linarith only [h₂ huv,half_density ν hm hv]

end UniqueCFT.Fusion
end
