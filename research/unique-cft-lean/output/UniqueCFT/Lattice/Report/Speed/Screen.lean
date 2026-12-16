module

public import UniqueCFT.Lattice.Report.Speed.Trial
public import UniqueCFT.Lattice.Report.ReverseFlip
public import UniqueCFT.Lattice.Report.ReverseDecay
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Two estimates for the tilted law appearing in the derivative.
Changing the radius has a small effect on interior tests. Replacing
the central coarse letter has a small effect on exterior tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open Response.Block (owner)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s j k m l : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {W : Allowed P s} {Y : Allowed P (s*n)}
    {x y : Site → P.menu.A} {f g : (Site → P.menu.A) → ℝ}
    {S : Finset Site} {B : ℝ}

def expect (D : Step P n w a) (j : ℕ) (x : Site → P.menu.A) (u : Space P.menu.A)
    (f : (Site → P.menu.A) → ℝ) : ℝ :=
  (D.posterior j x u).mean (fun z => f (Update.fill (input n j) a z))

theorem expect_gap (D : Step P n w a) (j : ℕ) (x : Site → P.menu.A) (u : Space P.menu.A)
    (h : ∀ z, |f z - g z| ≤ B) :
    dist (D.expect j x u f) (D.expect j x u g) ≤ B := by
  rw [Real.dist_eq,expect,expect,← Law.mean_sub]
  exact Law.abs_mean_bound _ (fun _ => h _)

theorem expect_scale (D : Step P n w a) (j : ℕ) (x : Site → P.menu.A) (u : Space P.menu.A)
    (f : (Site → P.menu.A) → ℝ) (c : ℝ) :
    D.expect j x u (fun z => c * f z) = c * D.expect j x u f :=
  Law.mean_const_mul _ _ _

theorem box_sub {i j : ℕ} (h : i ≤ j) : box i ⊆ box j :=
  fun _ hi => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans h)

private theorem scaled {r t C B : ℝ} (hb : 0 < B)
    (h : |B⁻¹ * r - B⁻¹ * t| ≤ C) : dist r t ≤ B*C := by
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb] at h
  exact (Real.dist_eq _ _).trans_le h

namespace Realized

variable (h : D.Realized W Y)

include h in
theorem inside_unit (hk : k ≤ m) (hj : m ≤ j)
    (hc : ∀ i ∈ S, owner n i ∈ box k) (hf : Reads S f) (bf : ∀ z, |f z| ≤ 1) :
    |D.expect j x (W.radial w a) f -
      W.back D.positive (D.gain (W.radial w a)) Y.slot a (box m) x f| ≤
      Reach.budget (k+1) (box j) (box j) + Reach.budget (k+1) (box m) (box m) := by
  rw [expect,h.posterior_eq]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (h.1.exterior a (hk.trans hj) hc hf bf x (fun _ => a) (fun _ => a))
    (h.1.back_tail a hk (box_sub hj) (Finset.Subset.refl _) (fun _ _ => rfl) hc hf bf))

include h in
theorem inside (hk : k ≤ m) (hj : m ≤ j)
    (hc : ∀ i ∈ S, owner n i ∈ box k) (hf : Reads S f) (hb : 0 < B) (bf : ∀ z, |f z| ≤ B) :
    dist (D.expect j x (W.radial w a) f) (D.expect m x (W.radial w a) f) ≤
      B * (Reach.budget (k+1) (box j) (box j) + 3 * Reach.budget (k+1) (box m) (box m)) := by
  let g := fun z => B⁻¹ * f z
  have hg : Reads S g := fun z t he => congrArg (B⁻¹ * ·) (hf z t he)
  have bg (z) : |g z| ≤ 1 := by
    unfold g
    rw [abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb,mul_one]
    exact bf z
  have h₁ := h.inside_unit (x := x) hk hj hc hg bg
  have h₂ := h.inside_unit (x := x) hk le_rfl hc hg bg
  unfold g at h₁ h₂
  rw [expect_scale] at h₁ h₂
  apply scaled hb
  linarith only [h₁,h₂,abs_sub_le (B⁻¹ * D.expect j x (W.radial w a) f)
    (W.back D.positive (D.gain (W.radial w a)) Y.slot a (box m) x
      (fun z => B⁻¹ * f z)) (B⁻¹ * D.expect m x (W.radial w a) f),
    abs_sub_comm (W.back D.positive (D.gain (W.radial w a)) Y.slot a (box m) x
      (fun z => B⁻¹ * f z)) (B⁻¹ * D.expect m x (W.radial w a) f)]

include h in
theorem outside (hm : m ≤ j) (hxy : ∀ i ≠ 0, x i = y i)
    (hf : Reads S f) (hs : ∀ i ∈ S, i ∉ box (n*(m+3)))
    (hb : 0 < B) (bf : ∀ z, |f z| ≤ B) :
    dist (D.expect j x (W.radial w a) f) (D.expect j y (W.radial w a) f) ≤
      B * (3 * Reach.budget 1 (box m) (box m) / P.menu.floor^2) := by
  let J := input n j
  let g := fun z => B⁻¹ * f (Update.fill J a z)
  have hg : Reads (remote J n m) g := by
    intro z t he
    apply congrArg (B⁻¹ * ·)
    apply hf
    intro i hi
    unfold Update.fill
    split
    · exact he _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs i hi⟩)
    · rfl
  have bg (z) : |g z| ≤ 1 := by
    unfold g
    rw [abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb,mul_one]
    exact bf _
  apply scaled hb
  rw [← expect_scale,← expect_scale,expect,expect,h.posterior_eq,h.posterior_eq]
  exact h.1.exterior_flip a x y (fun _ => a) (fun _ => a) hm (fun i _ => hxy i) hg bg

end Realized
end UniqueCFT.Report.Radial.Step
end
