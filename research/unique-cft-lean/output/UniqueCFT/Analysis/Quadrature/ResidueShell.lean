module

public import UniqueCFT.Analysis.Quadrature.Far
public import UniqueCFT.Analysis.Quadrature.ResidueCauchy
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Adjacent cutoff radii differ on a smooth shell. Inside the smaller
ball the difference vanishes exactly, even for a singular integrand. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature.Residue

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Shell (ρ χ : Point → ℝ) (A B : ℝ) : Prop where
  cont : Continuous ρ
  scale : ∀ a : ℝ, 0 < a → ∀ x, ρ (a • x) = a * ρ x
  smooth : ContDiff ℝ 1 χ
  unit : ∀ x, ρ x ≤ 1 → χ x = 1
  radius : 1 ≤ A
  nonneg : 0 ≤ B
  outside : ∀ x, A < ‖x‖ → χ x = 0
  value : ∀ x, ‖χ x‖ ≤ B
  gradient : ∀ x, ‖fderiv ℝ χ x‖ ≤ B

structure Decay (ρ : Point → ℝ) (g : Point → E) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  smooth : ∀ x, 1 ≤ ρ x → ContDiffAt ℝ 1 g x
  value : ∀ x, 1 ≤ ρ x → ‖g x‖ ≤ C*(ρ x)^(-5/2:ℝ)
  gradient : ∀ x, 1 ≤ ρ x → ‖fderiv ℝ g x‖ ≤ C*(ρ x)^(-7/2:ℝ)

def piece (χ : Point → ℝ) (g : Point → E) (r : ℝ) (x : Point) := χ (r⁻¹ • x) • g x

def jump (χ : Point → ℝ) (g : Point → E) (r R : ℝ) (x : Point) :=
  piece χ g R x - piece χ g r x

variable {ρ χ : Point → ℝ} {g : Point → E} {A B C r R : ℝ}

theorem shell (hρ : Continuous ρ)
    (hscale : ∀ a : ℝ, 0 < a → ∀ x, ρ (a • x) = a * ρ x)
    (hχ : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ)
    (hone : ∀ x, ρ x ≤ 1 → χ x = 1) : ∃ A B, Shell ρ χ A B := by
  obtain ⟨a,ha⟩ := hk.isCompact.isBounded.exists_norm_le
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuous hχ.continuous
  obtain ⟨d,hd⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv one_ne_zero)
  refine ⟨max 1 a,max b d,hρ,hscale,hχ,hone,le_max_left _ _,
    (norm_nonneg _).trans ((hb 0).trans (le_max_left _ _)),?_,
    fun x => (hb x).trans (le_max_left _ _),fun x => (hd x).trans (le_max_right _ _)⟩
  intro x hx
  by_contra hn
  exact hx.not_ge ((ha x (subset_tsupport χ hn)).trans (le_max_right _ _))

theorem Shell.inner (h : Shell ρ χ A B) (hr : 0 < r) (hR : r ≤ R)
    {x : Point} (hx : ρ x ≤ r) : jump χ g r R x = 0 := by
  have he (u : ℝ) (hu : r ≤ u) : χ (u⁻¹ • x) = 1 := by
    have hp := hr.trans_le hu
    apply h.unit
    rw [h.scale _ (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hx.trans hu
  rw [jump,piece,piece,he _ hR,he _ le_rfl,sub_self]

theorem Shell.outer (h : Shell ρ χ A B) (hr : 0 < r) (x : Point)
    (hx : r*A < ‖x‖) : piece χ g r x = 0 := by
  have hv : A < ‖r⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),lt_inv_mul_iff₀ hr]
    exact hx
  rw [piece,h.outside _ hv,zero_smul]

theorem Shell.piece_smooth (h : Shell ρ χ A B) (d : Decay ρ g C)
    (x : Point) (hx : 1 ≤ ρ x) (u : ℝ) : ContDiffAt ℝ 1 (piece χ g u) x := by
  have hh : ContDiff ℝ 1 (fun y : Point => χ (u⁻¹ • y)) :=
    h.smooth.comp (show ContDiff ℝ 1 (fun y : Point => u⁻¹ • y) by fun_prop)
  exact hh.contDiffAt.smul (d.smooth x hx)

theorem Shell.local_zero (h : Shell ρ χ A B) (hr : 0 < r) (hR : r ≤ R)
    {x : Point} (hx : ρ x < r) : jump χ g r R =ᶠ[𝓝 x] (fun _ => 0) :=
  (h.cont.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hy => h.inner hr hR hy.le

theorem Shell.smooth_jump (h : Shell ρ χ A B) (d : Decay ρ g C)
    (hr : 2 ≤ r) (hR : r ≤ R) : ContDiff ℝ 1 (jump χ g r R) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_or_ge (ρ x) r with hx | hx
  · exact (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      (h.local_zero (by linarith only [hr]) hR hx)
  · have ht : 1 ≤ ρ x := by linarith only [hr,hx]
    exact (h.piece_smooth d x ht R).sub (h.piece_smooth d x ht r)

end UniqueCFT.Rigidity.Quadrature.Residue
end
