module

public import UniqueCFT.Lattice.Report.Response.Limit
import UniqueCFT.Lattice.Mixing.Parity
import UniqueCFT.Lattice.Mirror.Translate
import IsingI.Harnack.Cut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Symmetries of the magnetic coefficient on local spin readings.
Spin reversal is exact before taking the remote limit. Translation uses
the directional limit and the relative two-point increment estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Topology

variable {ν : CriticalState} {L : Functional} {K : ℝ} {S : Finset Site}
    {F : SpinConfiguration → ℝ}

theorem ratio_reversal (ν : CriticalState) (hf : SpinLocal S F) (y : Site) :
    ratio ν y (fun σ => F (fun i => !(σ i))) = -ratio ν y F := by
  have he := (hf.product (spin_local y)).integral_reversal ν
  have hs (σ : SpinConfiguration) :
      spinValue (fun i => !(σ i)) y = -spinValue σ y := by
    cases h : σ y <;> simp [spinValue,h]
  simp only [hs,mul_neg,integral_neg] at he
  rw [ratio,ratio,← he,neg_div,neg_neg]

theorem Magnetic.reversal (hL : Magnetic ν L K) (hf : SpinLocal S F) :
    L (fun σ => F (fun i => !(σ i))) = -L F := by
  obtain ⟨u,_,hu⟩ := hL.cluster
  refine tendsto_nhds_unique (hu _ _ hf.reversal) (((hu _ _ hf).neg).congr ?_)
  exact fun y => (ratio_reversal ν hf y).symm

theorem Magnetic.zero_of_even (hL : Magnetic ν L K) (hf : SpinLocal S F)
    (he : ∀ σ, F (fun i => !(σ i)) = F σ) : L F = 0 := by
  have h := hL.reversal hf
  rw [show (fun σ => F (fun i => !(σ i))) = F from funext he] at h
  exact eq_zero_of_neg_eq h.symm

theorem Magnetic.constant (hL : Magnetic ν L K) (c : ℝ) : L (fun _ => c) = 0 :=
  hL.zero_of_even (S := ∅) (fun _ _ _ => rfl) (fun _ => rfl)

theorem ratio_shift (ν : CriticalState) (hf : SpinLocal S F) (d y : Site) :
    ratio ν y (shiftReading d F) =
      ratio ν (y-d) F * (spinCorrelation ν (y-d) / spinCorrelation ν y) := by
  have he := (hf.product (spin_local (y-d))).integral_translate ν d
  simp only [shiftReading,spinValue,sub_add_cancel] at he
  unfold ratio shiftReading spinValue
  rw [he, ← mul_div_assoc,div_mul_cancel₀ _ (correlation_pos ν _).ne']

theorem Magnetic.shift (hL : Magnetic ν L K) (hd : SignedDeterminant ν) (hf : SpinLocal S F)
    (d : Site) : L (shiftReading d F) = L F := by
  obtain ⟨u,hu,h⟩ := hL.cluster
  have ht : Tendsto (fun y => latticeRadius (y-d)) u atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [hu.eventually (eventually_ge_atTop (n + latticeRadius d))] with y hy
    have hh := IsingI.Harnack.radius_triangle y d 0
    rw [sub_zero,sub_zero] at hh
    omega
  have h₁ := hL.tendsto hd hf (z := fun y => y-d) ht
  have h₂ := tendsto_relative_shift ν (y := id) hu d
  have h₃ := h₁.mul h₂
  rw [mul_one] at h₃
  exact tendsto_nhds_unique (h _ _ (hf.shift d))
    (h₃.congr fun y => (ratio_shift ν hf d y).symm)

end UniqueCFT.Report.Response
end
