module

public import UniqueCFT.Lattice.Report.Null.LeadingVacuum
import Mathlib.Tactic.NormNum

/-! The spin-even part of the real vacuum has constant sections.
This eliminates a resonant homomorphism even after scalar extension,
provided it annihilates the constant reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped TensorProduct

variable {E H K N V A : Type}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]
    [AddCommGroup K] [Module ℝ K] [AddCommGroup N] [Module ℝ N]
    [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module A V]
    {B : Base A} {D : Mode ℝ E N H}

include A in
private theorem halve_zero {x : V} (h : x+x = 0) : x = 0 := by
  have h₂ : IsUnit (2:A) := by
    simpa only [map_ofNat] using
      ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)).map (algebraMap ℝ A))
  have he := congrArg ((↑h₂.unit⁻¹ : A) • ·) (show (2:A) • x = 0 by rw [two_smul,h])
  rwa [smul_smul,show (↑h₂.unit⁻¹ : A) * 2 = 1 from h₂.unit.inv_mul,one_smul,smul_zero] at he

theorem System.noLeading_constant (P : System B (D.scalar A)) (Z : Mode ℝ E N K)
    (hr : D.r = Z.r) (hi : D.incl = Z.incl)
    {c : A} (hc : c = algebraMap ℝ A Z.value)
    {S I : Module.End ℝ E} {k : ℕ} {u : E}
    (hz : ∀ y, ∃ t : ℝ, Z.U y + S (Z.U y) = t • u) :
    NoLeading B (withConstants (LinearMap.range P.σ) ((1:A) ⊗ₜ[ℝ] u))
      P.R (S.baseChange A) (I.baseChange A) c k V := by
  subst c
  intro Y F hf hl hn hs _
  have hu : Y ((1:A) ⊗ₜ[ℝ] u) = 0 := hn _ (withConstants_mem _ _)
  have hu' (a : A) : Y (a ⊗ₜ[ℝ] u) = 0 := by
    rw [tmul_eq_smul_one_tmul,map_smul,hu,smul_zero]
  refine (P.relabel Z hr hi).erase_intertwiner hf hl
    (fun n => hn _ (withConstants_le _ _ ⟨n,rfl⟩)) ?_
  intro z
  change Y (Z.U.baseChange A z) = 0
  induction z using TensorProduct.inductionOn with
  | tmul a y =>
    obtain ⟨t,ht⟩ := hz y
    have he := congrArg (fun x => Y (a ⊗ₜ[ℝ] x)) ht
    change Y (a ⊗ₜ[ℝ] (_+_)) = Y (a ⊗ₜ[ℝ] (t • u)) at he
    have hS := hs (a ⊗ₜ[ℝ] Z.U y)
    rw [LinearMap.baseChange_tmul] at hS
    rw [tmul_add,← smul_tmul,hu',map_add,hS] at he
    rw [LinearMap.baseChange_tmul]
    exact halve_zero (A := A) he
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]

end UniqueCFT.Report.Null
end
