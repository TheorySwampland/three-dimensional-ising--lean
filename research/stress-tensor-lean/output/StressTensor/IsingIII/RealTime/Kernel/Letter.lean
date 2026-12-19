module

public import StressTensor.IsingIII.RealTime.Kernel.Domain
public import StressTensor.IsingIII.RealTime.Kernel.Product

/-! Every positive double gap gives a bounded matrix. Consistency under
shortening suffices to compare finite products at different common
widths. The energy cost is used only for the separate quantitative estimate. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Kernel

open UniqueCFT UniqueCFT.GNS.Spectrum Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open UniqueCFT.Diamond.Domain (vertical vertical_im)
open scoped InnerProductSpace Topology

variable {R : WightmanFamily 2} {n : ℕ} {z w : ComplexConfig 2 n} {ε δ : ℝ}

/-- A point reading at the spatial origin on the original GNS space.
Both species below are obtained from the corresponding shell matrices. -/
structure Letter (R : WightmanFamily 2) where
  op : ∀ {s t : ℝ}, 0 < s → 0 < t → Op R
  shorten : ∀ {s t u v : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v),
    u ≤ s → v ≤ t → ∀ x,
      op hs ht x = (timeHeat R).T (s-u) (op hu hv ((timeHeat R).T (t-v) x))
  cost : ℝ
  nonneg : 0 ≤ cost
  bound : ∀ {s : ℝ} (hs : 0 < s), s ≤ 1 → ‖op hs hs‖ ≤ cost * (s^3)⁻¹

theorem delay_twice (ε : ℝ) : delay (2*ε) = delay ε + delay ε := by
  rw [two_mul, delay_add]

theorem step_split (z : ComplexConfig 2 n) (i : Fin n) (hi : i.val+1 < n) (ε δ : ℝ) :
    step δ z i = delay (ε-δ) + (step ε z i + delay (ε-δ)) := by
  rw [step_eq _ _ _ hi, step_eq _ _ _ hi, delay_twice, delay_twice, delay_sub]
  abel

theorem heat_step (R : WightmanFamily 2) (hz : Fits z ε) (hd : δ ≤ ε) (i : Fin n)
    (hi : i.val+1 < n) (x : GNS.space R) :
    (timeHeat R).T (ε-δ) (Tube.Z R (step ε z i) ((timeHeat R).T (ε-δ) x)) =
      Tube.Z R (step δ z i) x := by
  have hh := sub_nonneg.mpr hd
  have hc := delay_closed hh
  have hZ (ξ : GNS.space R) : Tube.Z R (delay (ε-δ)) ξ = (timeHeat R).T (ε-δ) ξ :=
    Tube.Z_heat R hh ξ
  rw [step_split z i hi ε δ, Tube.Z_add R hc (Tube.closed_add (hz.step_mem i) hc),
    Tube.Z_add R (hz.step_mem i) hc, hZ, hZ]

variable (A : Fin n → Letter R)

/-- One letter and the residual complex displacement to its right.
At the last slot the displacement is zero. -/
def factor (he : 0 < ε) (z : ComplexConfig 2 n) (i : Fin n) : Op R :=
  (A i).op he he * Tube.Z R (step ε z i)

def sample (he : 0 < ε) (z : ComplexConfig 2 n) : ℂ :=
  expectation (factor A he z)

theorem sample_shorten (he : 0 < ε) (hd : 0 < δ) (hz : Fits z ε) (hle : δ ≤ ε) :
    sample A he z = sample A hd z := by
  refine compare_expectation _ _ (fun _ x => (timeHeat R).T (ε-δ) x) ?_ ?_
    (fun _ => heat_bra R (sub_nonneg.mpr hle))
  · intro i hi x
    simp only [factor, mul_apply_eq_comp, (A i).shorten he he hd hd hle hle,
      heat_step R hz hle i hi]
  intro i hi
  simp only [factor, mul_apply_eq_comp, step_end _ _ i hi, Tube.Z_zero,
    (A i).shorten he he hd hd hle hle, heat_vacuum R Diamond.time time_future (sub_nonneg.mpr hle)]

theorem sample_eq (he : 0 < ε) (hd : 0 < δ) (hz : Fits z ε) (hw : Fits z δ) :
    sample A he z = sample A hd z := by
  rcases le_total δ ε with h | h
  · exact sample_shorten A he hd hz h
  exact (sample_shorten A hd he hw h).symm

/-- The point value on the difference-only tube, set to zero outside it. -/
def value (z : ComplexConfig 2 n) : ℂ := by
  classical
  exact if hz : z ∈ ordered n then sample A (exists_room hz).choose_spec.1 z else 0

theorem value_eq (he : 0 < ε) (hz : Fits z ε) : value A z = sample A he z := by
  have ho := hz.ordered he
  rw [value, dite_eq_left ho]
  exact sample_eq A _ he (exists_room ho).choose_spec.2.fits hz

theorem value_prod (he : 0 < ε) (hz : Fits z ε) :
    value A z = ⟪GNS.vacuum R, (List.ofFn fun i =>
      (A i).op he he * Tube.Z R (step ε z i)).prod (GNS.vacuum R)⟫_ℂ :=
  value_eq A he hz

theorem value_zero (A : Fin 0 → Letter R) (z : ComplexConfig 2 0) : value A z = 1 := by
  rw [value_eq A one_pos (fun i => i.elim0), sample, expectation_zero]

theorem value_one (A : Fin 1 → Letter R) (z : ComplexConfig 2 1) (he : 0 < ε) :
    value A z = ⟪GNS.vacuum R, (A 0).op he he (GNS.vacuum R)⟫_ℂ := by
  rw [value_prod A he (by intro i hi; omega)]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    mul_apply_eq_comp, step_end ε z 0 (by simp), Tube.Z_zero]

end StressTensor.IsingIII.RealTime.Kernel
end
