module

public import UniqueCFT.Entropy.Pulse.FlatDual
public import UniqueCFT.Geometry.Pulse.PlaneShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The planar base case in the standard centered coordinates. The
translation used to move both caps is already part of the cut data. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set Sweep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {S : System H} {T : Translation H} {R L : ℝ}

/-- A one-sided planar duality statement is enough. -/
theorem plane_dual_of_shift (hc : T.Covariant N.alg)
    {A U : Set ℂ} {d : ℂ} (ha : IsOpen A) (hu : IsOpen U)
    (he : (fun z => z + d) ⁻¹' A = U)
    (hd : (planeNet N U).commutant ≤ planeNet N (closure U)ᶜ) :
    (planeNet N A).commutant ≤ planeNet N (closure A)ᶜ := by
  rw [planeNet_open _ ha,planeNet_open _ isClosed_closure.isOpen_compl]
  rw [planeNet_open _ hu,planeNet_open _ isClosed_closure.isOpen_compl] at hd
  intro B hB
  have hb := hc.pull hB (plane d)
  rw [shifted_develop,he] at hb
  have ht := hd hb
  have he' := shifted_develop_exterior d A
  rw [he] at he'
  rw [← he'] at ht
  have hx := (hc (plane d) _ _).mp ht
  rwa [T.act_add,add_neg_cancel,Translation.act,neg_zero,T.zero,one_mul,mul_one] at hx

theorem capWindow_shift (R L : ℝ) :
    (fun z => z + (⟨0,R⟩ : ℂ)) ⁻¹' capWindow (2*R) L = tube R 0 L := by
  ext z
  have he : capWidth (2*R) (z.im + R) = chord R z.im := by
    unfold capWidth chord
    congr 1
    ring
  have h₁ : 0 < z.im + R ↔ -R < z.im := by constructor <;> intro h <;> linarith
  have h₂ : z.im + R < 2*R ↔ z.im < R := by constructor <;> intro h <;> linarith
  simp only [mem_preimage, capWindow, mem_ofPred_eq, Complex.add_re, Complex.add_im,
    add_zero, he, mem_tube, abs_lt, zero_sub, h₁, h₂, and_assoc]

theorem FlatDual.of_tube (hc : T.Covariant N.alg)
    (hd : (planeNet N (tube R 0 L)).commutant ≤ planeNet N (closure (tube R 0 L))ᶜ) :
    FlatDual (planeNet N) (2*R) L :=
  plane_dual_of_shift hc (open_capWindow _ _) (isOpen_tube _ _ _) (capWindow_shift R L) hd

theorem capped_flat_of_tube (D : CutData S) (hh : HorizontalRemoval S.net)
    (hd : (planeNet S.net (tube R 0 L)).commutant ≤ planeNet S.net (closure (tube R 0 L))ᶜ)
    (ha : 0 < 2*R) (hL : 0 ≤ L) :
    (S.net.alg (Rails.flat ha hL).capped).commutant = exterior S.net (Rails.flat ha hL) :=
  (FlatDual.of_tube D.covariant hd).capped D.locality hh ha hL

end UniqueCFT.Entropy.Pulse
end
