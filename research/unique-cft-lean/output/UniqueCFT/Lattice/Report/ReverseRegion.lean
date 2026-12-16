module

public import UniqueCFT.Lattice.Report.Speed.Closed
public import UniqueCFT.Lattice.Report.ReverseExterior
import Mathlib.Tactic.Linarith

/-! A prescribed exterior at the fine scale in the finite Bayes rule.
The interior error bound extends to every point of the compact domain
uniformly in the exterior. -/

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

def fixedExterior (D : Step P n w a) (j : ℕ) (x e : Site → P.menu.A)
    (u : Space P.menu.A) (f : (Site → P.menu.A) → ℝ) :=
  ((finite w e (fun _ : ↥(input n j) => a) u).observed
    ((D.instrument u).compile (input n j) a).law (box j) x).mean
      (fun z => f (Instrument.overwrite (input n j) e z))

set_option maxHeartbeats 500000 in
theorem fixedExterior_continuous (D : Step P n w a) (j : ℕ) (x e : Site → P.menu.A)
    (f : (Site → P.menu.A) → ℝ) : Continuous (fun v => D.fixedExterior j x e v f) := by
  let q := fun v => finite w e (fun _ : ↥(input n j) => a) v
  let T := fun v => (D.instrument v).compile (input n j) a
  let L := fun v => (T v).probability (box j) x
  have hm (k : Site) (z : ↥(input n j) → P.menu.A) :
      Continuous (fun v => ((T v).law k z).mass (x k)) := by
    let F := D.rule
    let z' := table (a := a) n j z k
    let b := fun l => Response.Block.U n (F.test l) P.menu.mark z'
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (((F.regular (x k)).2 _).fun_comp
      ((D.analytic v).smul (analyticAt_const (v := b)))).continuousAt
  have hl (z) : Continuous (fun v => L v z) :=
    continuous_finsetProd _ fun i _ => hm i z
  have hq (z) : Continuous (fun v => (q v).mass z) :=
    continuous_iff_continuousAt.mpr fun v =>
      (analytic_mass w e z (fun _ : ↥(input n j) => a) v).continuousAt
  have hp (v) : 0 < (q v).mean (L v) :=
    (q v).mean_pos fun _ => Finset.prod_pos fun _ _ => Law.positive _ _
  simp only [fixedExterior, Law.observed, Law.tilt_mean]
  exact (continuous_finsetSum _ fun z _ =>
    (hq z).mul ((hl z).mul (continuous_const (y := f (Instrument.overwrite _ e z))))).div
    (continuous_finsetSum _ fun z _ => (hq z).mul (hl z)) fun v => (hp v).ne'

theorem Realized.exterior_unit (h : D.Realized W Y) (hk : k ≤ j)
    (hc : ∀ i ∈ S, owner n i ∈ box k) (hf : Reads S f) (bf : ∀ z, |f z| ≤ 1)
    (x e : Site → P.menu.A) :
    |D.fixedExterior j x e (W.radial w a) f -
      W.back D.positive (D.gain (W.radial w a)) Y.slot a (box j) x f| ≤
      Reach.budget (k+1) (box j) (box j) := by
  have hs : S ⊆ input n j := by
    refine Finset.Subset.trans ?_
      (Update.cell_inputs_subset (P.menu.rule Y.slot) D.positive
        (D.gain (W.radial w a)) P.menu.mark j)
    intro i hi
    exact ((P.menu.rule Y.slot).mem_inputs _ _ _ _ _).mpr (box_sub hk (hc i hi))
  have he : (fun z => f (Instrument.overwrite (input n j) e z)) =
      fun z => f (Update.fill (input n j) a z) := by
    funext z
    exact hf _ _ fun i hi => by simp [Instrument.overwrite,Update.fill,hs hi]
  rw [fixedExterior,he,W.finite_radial]
  have hh := h.1.exterior a hk hc hf bf x e (fun _ => a)
  rw [h.2] at hh ⊢
  exact hh

theorem Realized.exterior_bound (h : D.Realized W Y) (hk : k ≤ m) (hj : m ≤ j)
    (hc : ∀ i ∈ S, owner n i ∈ box k)
    (hf : Reads S f) (hb : 0 < C) (bf : ∀ z, |f z| ≤ C)
    (x e : Site → P.menu.A) :
    dist (D.fixedExterior j x e (W.radial w a) f) (D.expect m x (W.radial w a) f) ≤
      C * (Reach.budget (k+1) (box j) (box j) + 3 * Reach.budget (k+1) (box m) (box m)) := by
  let g := fun z => C⁻¹ * f z
  have hg : Reads S g := fun z t he => congrArg (C⁻¹ * ·) (hf z t he)
  have bg (z) : |g z| ≤ 1 := by
    unfold g
    rw [abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb,mul_one]
    exact bf z
  have h₁ := h.exterior_unit (hk.trans hj) hc hg bg x e
  have h₂ := h.1.back_tail a hk (box_sub hj) (Finset.Subset.refl _) (x := x)
    (fun _ _ => rfl) hc hg bg
  have h₃ := h.inside_unit (x := x) hk le_rfl hc hg bg
  have ht := (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  rw [abs_sub_comm] at h₃
  have hs := (abs_sub_le _ _ _).trans (add_le_add ht h₃)
  have he : D.fixedExterior j x e (W.radial w a) g =
      C⁻¹ * D.fixedExterior j x e (W.radial w a) f := Law.mean_const_mul _ _ _
  rw [he,show D.expect m x (W.radial w a) g = C⁻¹ * D.expect m x (W.radial w a) f from
    expect_scale _ _ _ _ _ _,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hb),
    inv_mul_le_iff₀ hb] at hs
  rw [Real.dist_eq]
  exact hs.trans_eq (by ring)

theorem domain_exterior (D : Step P n w a) (hu : u ∈ D.inputs) (hk : k ≤ m) (hj : m ≤ j)
    (hc : ∀ i ∈ S, owner n i ∈ box k)
    (hf : Reads S f) (hb : 0 < C) (bf : ∀ z, |f z| ≤ C)
    (e : Site → P.menu.A) :
    dist (D.fixedExterior j x e u f) (D.expect m x u f) ≤
      C * (Reach.budget (k+1) (box j) (box j) + 3 * Reach.budget (k+1) (box m) (box m)) :=
  D.domain_le hu ((D.fixedExterior_continuous _ _ _ _).dist (D.fixed_continuous _ _ _))
    (fun h => h.exterior_bound hk hj hc hf hb bf x e)

end UniqueCFT.Report.Radial.Step
end
