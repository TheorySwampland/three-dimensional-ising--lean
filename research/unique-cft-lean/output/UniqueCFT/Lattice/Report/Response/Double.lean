module

public import UniqueCFT.Lattice.Report.Response.Projection
public import UniqueCFT.Lattice.Report.Response.Principal
import IsingI.Harnack.Cut
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring

/-! Two local observables with zero magnetic coefficient gain a power
at each end. A single common separating shell suffices, without requiring
the two local observables themselves to be centered. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Transfer (shell mem_shell separates_shell)
open IsingI.Harnack (mem_cube radius_triangle radius_symm)

variable {ν : CriticalState} {L : Functional} {b r R : ℕ} {C ζ : ℝ}
    {d : Site} {T : Finset Site} {F H : SpinConfiguration → ℝ}

theorem Principal.zero (h : Principal ν L b C ζ)
    (hr : 0 < r) (hR : b*r ≤ R) (ht : ∀ x ∈ T, R ≤ latticeRadius x)
    (hf : SpinLocal (box r) F) (hh : SpinLocal T H) (hz : L F = 0) :
    |spinCov ν F H| ≤ C * ((r : ℝ) / R)^ζ * (arm ν R / arm ν r) * size ν F * size ν H := by
  simpa only [hz,zero_mul,sub_zero] using h r R hr hR T ht F H hf hh

private theorem shell_shift (hsep : 2*R ≤ latticeRadius d) :
    ∀ x ∈ translate (-d) (shell 0 R), R ≤ latticeRadius x := by
  intro x hx
  rw [mem_translate,mem_shell,sub_zero,sub_neg_eq_add] at hx
  have hd := radius_triangle d (x+d) 0
  rw [radius_symm d (x+d),add_sub_cancel_right,sub_zero,sub_zero,hx] at hd
  omega

theorem Principal.predicted_zero (h : Principal ν L b C ζ) (hr : 0 < r)
    (hR : b*r ≤ R) (hsep : 2*R ≤ latticeRadius d)
    (hh : SpinLocal (box r) H) (hz : L H = 0) :
    size ν (centeredPrediction ν (translate d (box r)) (shell 0 R) (shiftReading d H)) ≤
      C * ((r : ℝ) / R)^ζ * (arm ν R / arm ν r) * size ν H := by
  obtain ⟨G,hG,hs,he⟩ := centered_test ν (shell 0 R) (hh.shift d)
  have hm := h.zero hr hR (shell_shift hsep) hh (hG.shift (-d)) hz
  have h₁ : size ν (shiftReading (-d) G) = 1 := size_sign ν
    (fun σ => hs (fun x => σ (x + -d)))
  have h₂ : shiftReading d (shiftReading (-d) G) = G := by
    funext σ
    simp [shiftReading,add_assoc]
  rw [h₁,mul_one,← covariance_shift ν hh (hG.shift (-d)) d,h₂] at hm
  rw [he]
  exact (le_abs_self _).trans hm

/-- Quantitative double gain at any separation larger than the two
shell radii. The local tests may be unrelated. -/
theorem Principal.double (h : Principal ν L b C ζ) (hb : 2 ≤ b) (hc : 0 < C)
    (hr : 0 < r) (hR : b*r ≤ R) (hsep : 2*R ≤ latticeRadius d)
    (hf : SpinLocal (box r) F) (hh : SpinLocal (box r) H) (hf₀ : L F = 0) (hh₀ : L H = 0) :
    |spinCov ν F (shiftReading d H)| ≤
      (C * ((r : ℝ)/R)^ζ * (arm ν R / arm ν r))^2 * size ν F * size ν H := by
  have hlt : r < R := lt_of_lt_of_le (by omega : r < 2*r)
    ((Nat.mul_le_mul_right _ hb).trans hR)
  have hcut := separates_shell ν (o := 0) (s := R) (A := box r) (B := translate d (box r))
    (fun i hi => by rw [sub_zero]; exact (mem_box_iff_latticeRadius_le.mp hi).trans_lt hlt)
    (fun i hi => by
      have hd := radius_triangle d i 0
      rw [radius_symm d i,sub_zero] at hd
      have hx := mem_cube.mp hi
      omega)
  have hh' := h.predicted_zero hr hR hsep hh hh₀
  have ht (i : Site) (hi : i ∈ shell 0 R) : R ≤ latticeRadius i := by
    rw [mem_shell,sub_zero] at hi
    exact hi.ge
  rw [← covariance_centered hcut hf (hh.shift d)]
  apply (h.zero hr hR ht hf (centered_local _ _ _ _) hf₀).trans
  have hu := arm_pos ν r
  have hv := arm_pos ν R
  have hw := size_nonneg ν F
  exact (mul_le_mul_of_nonneg_left hh' (by positivity)).trans_eq (by ring)

end UniqueCFT.Report.Response
end
