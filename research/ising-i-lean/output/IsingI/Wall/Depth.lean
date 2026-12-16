module

public import IsingI.Wall.Step
public import IsingI.Wired.FaceField
public import IsingI.Wired

/-! Choose the first admissible positive depth for each dyadic level.
Between consecutive first depths every intervening layer supplies a finite
wall witness, which is exactly what the pressure estimate requires. -/

@[expose] public section
noncomputable section
namespace IsingI.Wall

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

/-- The finite homogeneous-field estimate used for the layer argument.
It allows the full bubble loss at each radius. -/
def SmallField (ν : CriticalState) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R → FieldCap (strength ν c R) (level ν R)

/-- The first valid depths obey a common step bound, including integer
rounding. No monotonicity of a limiting half-space response is required. -/
theorem layer_bound_of_small_field (ν : CriticalState) (h : SmallField ν) :
    WiredLayerBound ν := by
  classical
  obtain ⟨c, hc, hcap⟩ := h
  obtain ⟨B, hB, hbudget⟩ := exists_pressure_budget ν
  obtain ⟨K, hK, hcost⟩ := exists_cost_comparison ν hc hB
  have hreach (m : ℕ) : ∃ n : ℕ, 0 < n ∧ AtLevel n (level ν (2^m)) :=
    exists_level (strength_pos ν hc (by positivity)) (level_pos ν _) (hcap _ (by positivity))
  let d (m : ℕ) := Nat.find (hreach m)
  have hlevel (m : ℕ) : AtLevel (d m) (level ν (2^m)) := (Nat.find_spec (hreach m)).2
  refine ⟨fun m => d m + 1, K, hK, fun m => wiredArm_le (hlevel m), ?_⟩
  intro m
  let k := d (m+1) - d m - 1
  have hbad (i : ℕ) (hi : i ∈ Finset.Ioc (d m) (d m + k)) :
      ¬AtLevel i (level ν (2^(m+1))) := by
    obtain ⟨hil, hiu⟩ := Finset.mem_Ioc.mp hi
    have hlt : i < d (m+1) := by unfold k at hiu; omega
    exact fun hi => Nat.find_min (hreach (m+1)) hlt ⟨by omega, hi⟩
  have hstep : (k : ℝ) ≤ K * wiredCost ν (2^(m+1)) := by
    apply hcost _ (by positivity)
    rw [pow_succ'] at hbad ⊢
    exact hbudget (2^m) (d m) k _ (strength_pos ν hc (by positivity)) (hlevel m)
      (hcap _ (by positivity)) hbad
  have hdepth : (↑(d (m+1) + 1) : ℝ) ≤ (↑(d m + 1) : ℝ) + 1 + k := by
    exact_mod_cast (show d (m+1) + 1 ≤ d m + 1 + 1 + k by unfold k; omega)
  exact hdepth.trans (by gcongr)

end IsingI.Wall
end
