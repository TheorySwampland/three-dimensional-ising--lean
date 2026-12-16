module

public import UniqueCFT.Lattice.Reserve.Window
public import UniqueCFT.Lattice.Transfer.Odds
import UniqueCFT.Entropy.Transfer.Observation
import UniqueCFT.Lattice.Observation.CellSupport

/-!
# Uniform odds at positive physical separation

Finite families of nonnegative functions on two regions inherit the odds
bound from the actual block laws. Only the first region has to be bounded.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling.Reserve

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Mixing
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Entropy Entropy.Transfer
open scoped Topology

variable {ν : CriticalState} {ι κ : Type*}

theorem spin_table {S T : Finset Site} {C : ℝ} (h : CrossRatioBound (pair ν.val S T) C)
    {F : ι → SpinConfiguration → ℝ} {H : κ → SpinConfiguration → ℝ}
    (lf : ∀ i, SpinLocal S (F i)) (lh : ∀ j, SpinLocal T (H j))
    (hF : ∀ i σ, 0 ≤ F i σ) (hH : ∀ j σ, 0 ≤ H j σ) :
    CrossRatioBound (fun i j => ∫ σ, F i σ * H j σ ∂ν.val.toMeasure) C := by
  let f (i : ι) (s : Pattern S) := F i (extendSpin S s)
  let g (j : κ) (t : Pattern T) := H j (extendSpin T t)
  have e (i : ι) (j : κ) :
      (∫ σ, F i σ * H j σ ∂ν.val.toMeasure) =
        ∑ s, f i s * ∑ t, g j t * pair ν.val S T s t := by
    have hf (σ : SpinConfiguration) : F i σ = f i (readPattern S σ) := ((lf i).factor σ).symm
    have hg (σ : SpinConfiguration) : H j σ = g j (readPattern T σ) := ((lh j).factor σ).symm
    simp_rw [hf, hg]
    rw [integral_test ν.val S T (fun s t => f i s * g j t)]
    simp only [Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  simp_rw [e]
  exact (h.mapRight g (fun j t => hH j _)).mapLeft f (fun i s => hF i _)

theorem exists_physical_odds (ν : CriticalState) {U V : Set (Point 2)}
    (hU : Bornology.IsBounded U) (hsep : ∃ d : ℝ, 0 < d ∧
      ∀ x ∈ U, ∀ y ∈ V, d ≤ dist x y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ e : ℝ, 0 < e → e ≤ ε →
      ∀ S T : Finset Site, (∀ i ∈ S, latticePoint e i ∈ U) →
        (∀ j ∈ T, latticePoint e j ∈ V) → CrossRatioBound (pair ν.val S T) C := by
  obtain ⟨d, hd, hdist⟩ := hsep
  obtain ⟨M, hM⟩ := hU.exists_norm_le
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (M / (d / 2)))
  have hk' : 0 < k := (Nat.cast_pos (α := ℝ)).mp
    (zero_lt_one.trans ((le_max_left _ _).trans_lt hk))
  have hm : M < (k : ℝ) * (d / 2) :=
    (div_lt_iff₀ (half_pos hd)).mp ((le_max_right _ _).trans_lt hk)
  obtain ⟨b, C, hb, hC, hc⟩ := Transfer.exists_pair_odds ν k hk'
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  refine ⟨C, hC, min (d / 2) (d / b), by positivity, ?_⟩
  intro e he he' S T hs ht
  let R := ⌊d / e⌋₊
  have hR : b ≤ R := Nat.le_floor ((le_div_iff₀ he).mpr
    ((mul_comm _ _).le.trans ((le_div_iff₀ hb').mp (le_min_iff.mp he').2)))
  have hlow : d / 2 ≤ e * R := by
    have hf := (div_lt_iff₀' he).mp (Nat.lt_floor_add_one (d / e))
    unfold R
    linarith only [hf, (le_min_iff.mp he').1]
  refine hc 0 R hR S T ?_ ?_
  · intro i hi
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
    apply le_of_mul_le_mul_left _ he
    rw [mul_left_comm, ← Observation.site_distance he]
    have hz : latticePoint e 0 = 0 := by ext; simp [latticePoint]
    rw [hz, dist_zero_right]
    exact ((hM _ (hs i hi)).trans hm.le).trans
      (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg k))
  · intro i hi j hj
    rw [← Nat.cast_le (α := ℝ)]
    apply le_of_mul_le_mul_left _ he
    rw [← Observation.site_distance he, dist_comm]
    exact ((le_div_iff₀' he).mp (Nat.floor_le (div_nonneg hd.le he.le))).trans
      (hdist _ (hs i hi) _ (ht j hj))

end UniqueCFT.Coupling.Reserve

end
