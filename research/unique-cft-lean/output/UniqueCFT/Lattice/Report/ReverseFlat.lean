module

public import UniqueCFT.Lattice.Report.ReverseRecord
public import UniqueCFT.Lattice.Report.Automatic
public import UniqueCFT.Lattice.Report.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The true single-step posterior flattens on each bounded local
fine-letter observable. The scale threshold is independent of the old
microscopic width and the size or frequency of the coarse record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s d n : ℕ} {B ε : ℝ}

namespace Allowed

variable (W : Allowed P s)

def array (J : Finset Site) := Instrument.array (fun j : ↥J => W.copies j.val)

theorem cubic (J : Finset Site) :
    Cubic (fun j : ↥J => W.copies j.val) Subtype.val 0 s := by
  refine ⟨W.pos, Subtype.val_injective, fun j x hx => ?_⟩
  rw [zero_add]
  have h := Seam.cell_radius (W.copies_sites j.val hx)
  omega

end Allowed

namespace Protocol

variable (P : Protocol ν p)

theorem eventually_influence (hB : 0 < B) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : P.menu.I, ∀ t : ℝ, |t| ≤ B * n →
      ∀ u : ℕ, u ≤ N → (u:ℝ) * ((P.menu.rule i).unitCost * (|t| / (n:ℝ)^3)) ≤ ε := by
  apply eventually_all.mpr
  intro i
  have hu := (P.menu.rule i).unitCost_nonneg P.menu.pos
  have ht : Tendsto (fun n : ℕ => (N:ℝ) * ((P.menu.rule i).unitCost * B) / (n:ℝ)^2)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_le_const he, eventually_gt_atTop 0] with n hn h t ha u hb
  refine (mul_le_mul (Nat.cast_le.mpr hb) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ (n:ℝ)^3)) hu)
    (by positivity) (by positivity)).trans ?_
  apply le_of_eq_of_le _ hn
  field_simp

/-- Posterior of the compiled formula, without any restriction on the
number of reported cells. For the exact posterior J contains their inputs. -/
theorem eventually_flat (l : ℕ) (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (i : P.menu.I) (t : ℝ), |t| ≤ B * n →
      ∀ s : ℕ, ∀ (W : Allowed P s) (a : P.menu.A) (J O : Finset Site)
        (S : Finset ↥J) (f : (↥J → P.menu.A) → ℝ) (y : Site → P.menu.A),
        (∀ j ∈ S, latticeRadius j.val ≤ l) → Reads S f → (∀ x, |f x| ≤ 1) →
        let T := ((P.menu.rule i).update hn t P.menu.mark).compile J a
        let q := (W.array J).law ν.val
        |(q.observed T.law O y).mean f - q.mean f| ≤ ε := by
  obtain ⟨d,hd,δ,hδ,h⟩ := exists_flat_posterior ν he
  filter_upwards [P.eventually_influence hB (box (d*(l+1))).card hδ]
    with n hc hn i t ht s W a J O S f y hs hf hg
  intro T q
  obtain ⟨G,hG,hg'⟩ := (W.cubic J).protect hd hs
  rw [← T.report_posterior]
  refine h _ (T.report O) S G f (O.restrict y) hG hf hg ?_
  intro x z hxz
  exact (((P.menu.rule i).report_bound P.menu.pos (fun b => (P.menu.unit b).le)
    hn t a J O).constant G (O.restrict y) x z hxz).trans (hc i t ht _ hg')

end Protocol
end UniqueCFT.Report
end
