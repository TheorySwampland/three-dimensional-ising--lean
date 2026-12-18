module

public import StressTensor.Local.Activate.Geometry
public import StressTensor.Affine.Norm.Interface
public import StressTensor.Affine.Partition.Velocity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A full-domain score under the true report. The factor (R/t)^4
depends on the scale ratio alone. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Activate

open Filter QFTModel.Ising3D StressTensor.Affine
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

theorem full_score (ν : CriticalState) (A : Tensor) (hg : Affine.Norm.GlobalBound ν 27) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ n ∧ 0 ≤ C ∧
      ∀ {R c : ℝ} {s t : ℕ} {M L : ℝ}, Admissible n c R s t M L →
      ∀ y ∈ innerBox R, ∀ Q, let b := schedule ν (outerBox R) s t y Q;
        L2Bound (reportLaw (prior ν (outerBox R)) (signal (outerBox R) b))
          (Affine.score ν (outerBox R) b (velocity A y) 0) (C*(R/t)^4) := by
  obtain ⟨B,hb,hB⟩ := Partition.tensor_bound A
  obtain ⟨C,hC,h⟩ := hg
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  refine ⟨max 1 n, C*(6*B), le_max_left .., by positivity, ?_⟩
  intro R c s t M L hw y hy Q
  let b := schedule ν (outerBox R) s t y Q
  obtain ⟨hs,_,ht,_,_⟩ := widths hw (by exact_mod_cast (le_max_left 1 n))
  have hs' := zero_lt_one.trans_le hs
  have ht' := hs'.trans_le hw.ordered
  have hR := zero_lt_one.trans_le hw.radius
  have hm := (one_le_div ht').mpr ht
  have hn' : max 1 n ≤ t := by exact_mod_cast hw.large.trans hw.ordered
  have hd (i : Site) (hi : i ∈ outerBox R) : (latticeRadius (i-y):ℝ) ≤ R/t*t := by
    rw [div_mul_cancel₀ _ ht'.ne']
    exact recenter hR.le hy hi
  obtain ⟨ha,ha'⟩ := Partition.velocity_local hb hB ht'.le hm y
  have hu := hn t ((le_max_right ..).trans hn') _ hm y (outerBox R) hd b
    (dose_upper ν hs' hw.ordered hw.comparable Q) Finset.univ (6*B*(R/t)) (by positivity)
    (velocity A y) ha (fun i j _ _ => ha' i j)
  have he : (fun ω => select Finset.univ (signal (outerBox R) b ω) 0) = signal (outerBox R) b := by
    funext ω
    ext i
    simp
  rw [he, show C*(R/t)^3*(6*B*(R/t)) = C*(6*B)*(R/t)^4 by ring] at hu
  exact hu

end StressTensor.Local.Activate
end
