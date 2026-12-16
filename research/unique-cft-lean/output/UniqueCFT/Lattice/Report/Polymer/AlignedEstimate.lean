module

public import UniqueCFT.Lattice.Report.Polymer.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform comparison on the full compact domain. Leaving two
coarse layers outside the observed core suffices for an arbitrary
prescribed fine exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D
open Response.Block (owner)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s j m k : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {W : Allowed P s} {Y : Allowed P (s*n)}
    {u : Space P.menu.A} {x : Site → P.menu.A}
    {f : (Site → P.menu.A) → ℝ} {S : Finset Site} {C : ℝ}

theorem Realized.aligned_unit (h : D.Realized W Y) (ho : Odd n) (hk : k ≤ m) (hj : m+2 ≤ j)
    (hc : ∀ i ∈ S, owner n i ∈ box k) (hf : Reads S f) (bf : ∀ z, |f z| ≤ 1)
    (x e : Site → P.menu.A) :
    |D.aligned j x e (W.radial w a) f -
      W.back D.positive (D.gain (W.radial w a)) Y.slot a (box m) x f| ≤
      Reach.budget (k+1) (box m) (box m) := by
  have hs : S ⊆ alignedInput n j := by
    refine Finset.Subset.trans ?_
      (aligned_inputs (P.menu.rule Y.slot) D.positive ho (D.gain (W.radial w a)) P.menu.mark j).le
    intro i hi
    exact ((P.menu.rule Y.slot).mem_inputs _ _ _ _ _).mpr
      (box_sub (by omega : k ≤ j) (hc i hi))
  have he : (fun z => f (Instrument.overwrite (alignedInput n j) e z)) =
      fun z => f (Update.fill (alignedInput n j) a z) := by
    funext z
    exact hf _ _ fun i hi => by simp [Instrument.overwrite,Update.fill,hs hi]
  rw [aligned,he,W.finite_radial]
  have hh := h.1.aligned_exterior a ho hk hj hc hf bf x e (fun _ => a)
  rw [h.2] at hh ⊢
  exact hh

theorem Realized.aligned_bound (h : D.Realized W Y) (ho : Odd n)
    (hk : k ≤ m) (hj : m+2 ≤ j) (hc : ∀ i ∈ S, owner n i ∈ box k)
    (hf : Reads S f) (hb : 0 < C) (bf : ∀ z, |f z| ≤ C) (x e : Site → P.menu.A) :
    dist (D.aligned j x e (W.radial w a) f) (D.expect m x (W.radial w a) f) ≤
      C * (3 * Reach.budget (k+1) (box m) (box m)) := by
  let g := fun z => C⁻¹ * f z
  have hg : Reads S g := fun z t he => congrArg (C⁻¹ * ·) (hf z t he)
  have bg (z) : |g z| ≤ 1 := by
    unfold g
    rw [abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb,mul_one]
    exact bf z
  have h₁ := h.aligned_unit ho hk hj hc hg bg x e
  have h₂ := h.inside_unit (x := x) hk le_rfl hc hg bg
  rw [abs_sub_comm] at h₂
  have hs := (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  have he : D.aligned j x e (W.radial w a) g =
      C⁻¹ * D.aligned j x e (W.radial w a) f := Law.mean_const_mul _ _ _
  rw [he,show D.expect m x (W.radial w a) g = C⁻¹ * D.expect m x (W.radial w a) f from
    expect_scale _ _ _ _ _ _,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb] at hs
  rw [Real.dist_eq]
  exact hs.trans_eq (by ring)

theorem aligned_core (D : Step P n w a) (hu : u ∈ D.inputs) (ho : Odd n)
    (hk : k ≤ m) (hj : m+2 ≤ j) (hc : ∀ i ∈ S, owner n i ∈ box k)
    (hf : Reads S f) (hb : 0 < C) (bf : ∀ z, |f z| ≤ C) (e : Site → P.menu.A) :
    dist (D.aligned j x e u f) (D.expect m x u f) ≤
      C * (3 * Reach.budget (k+1) (box m) (box m)) :=
  D.domain_le hu ((D.aligned_continuous _ _ _ _).dist (D.fixed_continuous _ _ _))
    (fun h => h.aligned_bound ho hk hj hc hf hb bf x e)

theorem aligned_estimate (D : Step P n w a) (hu : u ∈ D.inputs) (ho : Odd n)
    (hk : k+3 ≤ j) (hc : ∀ i ∈ S, owner n i ∈ box k)
    (hf : Reads S f) (hb : 0 < C) (bf : ∀ z, |f z| ≤ C) (e : Site → P.menu.A) :
    dist (D.aligned j x e u f) (D.expect (j-3) x u f) ≤
      C * (10 * Reach.budget (k+1) (box (j-3)) (box (j-3))) :=
  (D.aligned_core hu ho (by omega : k ≤ j-3) (by omega) hc hf hb bf e).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num)
      (Reach.budget_nonneg _ _ _)) hb.le)

end UniqueCFT.Report.Radial.Step
end
