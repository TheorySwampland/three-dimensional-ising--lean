module

public import StressTensor.Local.Activate.Screen
public import StressTensor.Local.Activate.Score
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exterior decay of an actual precision column. The only analytic
input left in this step is the uniform score bound on lattice patches. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Activate

open QFTModel.Ising3D StressTensor.Affine StressTensor.Affine.Exchange
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)

private theorem relax {m n : ℕ} {c R M L : ℝ} {s t : ℕ}
    (h : Admissible m c R s t M L) (hle : n ≤ m) : Admissible n c R s t M L :=
  { h with large := (Nat.cast_le.mpr hle).trans h.large }

private theorem cancel_cost {t R : ℝ} (ht : 0 < t) (hR : 0 < R) (C A K : ℝ) :
    A * (R / t)^4 * K * (C * (t / R)^8) = A*K*C*(t/R)^4 := by
  field_simp

/-- The constants are uniform over both admissible widths, the exterior
support and signed reading, and every translated central cell. -/
def ColumnBound (ν : CriticalState) (A : Tensor) : Prop :=
  ∃ B r c : ℝ, 0 ≤ B ∧ 0 < c ∧
    ∀ R s t M L, Admissible r c R s t M L →
    ∀ (T : Finset Site) (G : SpinConfiguration → ℝ), SpinLocal T G →
      (∀ i ∈ T, R/2 < (latticeRadius i:ℝ)) → ∀ y ∈ innerBox R,
      |Affine.Exchange.pairing ν
        (column ν (outerBox R) (schedule ν (outerBox R) s t y)
          (origin (outerBox R) t y) (velocity A y)) G| ≤ B*((t:ℝ)/R)^4*size ν G

theorem of_score (ν : CriticalState) (A : Tensor) (hg : Affine.Norm.GlobalBound ν 27) :
    ColumnBound ν A := by
  obtain ⟨n, C, hn, hC, hscreen⟩ := screened ν 8
  obtain ⟨m, E, _, hE, hscore⟩ := full_score ν A hg
  obtain ⟨b, K, _, hK, hodds⟩ := UniqueCFT.Transfer.exists_pair_odds ν 1 one_pos
  let k := max n (max m b)
  have hk : 1 ≤ k := hn.trans (le_max_left ..)
  have hK' := zero_le_one.trans hK
  refine ⟨E*K*C,k,1,by positivity,one_pos,?_⟩
  intro R s t M L hw T G hg' hT y hy
  have hR := zero_lt_one.trans_le hw.radius
  obtain ⟨hs,hd,_,_,_⟩ := widths hw (by exact_mod_cast hk)
  have hs' := zero_lt_one.trans_le hs
  have ht' := hs'.trans_le hw.ordered
  have hb : b ≤ t := by
    have hk' : k ≤ t := by exact_mod_cast hw.large.trans hw.ordered
    exact (le_max_right m b).trans ((le_max_right ..).trans hk')
  have hh := hodds 0 ⌊R/4⌋₊ (hb.trans (hd.trans (width_outer hR.le))) (outerBox R) T
    (fun i hi => by rw [sub_zero, one_mul]; exact mem_box_iff_latticeRadius_le.mp hi)
    (fun _ hi j hj => apart hR.le hi (hT j hj))
  have hl := column_le (ν := ν) (I := translate y (box t)) (u := velocity A y)
    (c := schedule ν (outerBox R) s t y) (origin (outerBox R) t y) hg' hK' hh
    (fun Q _ => upgrade ν hs' ht' Q)
    (fun Q _ => hscreen (relax hw (le_max_left ..)) y hy T hT Q)
    (fun Q _ => hscore (relax hw ((le_max_left m b).trans (le_max_right ..))) y hy
      (insert (origin (outerBox R) t y) Q))
  rw [cancel_cost ht' hR] at hl
  exact hl

end StressTensor.Local.Activate
end
