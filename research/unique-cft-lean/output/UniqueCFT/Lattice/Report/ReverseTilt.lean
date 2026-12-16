module

public import UniqueCFT.Lattice.Report.ReverseCompare
import Mathlib.Tactic.Linarith

/-! Screening under an arbitrary positive change of weight in the
remote fine-letter region. No probability lower bound on that weight
or on the external record is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D MeasureTheory Filter Mixing Response.Block
open Instrument (blockLaw region likelihood likelihood_integral_pos conditioned_mean)
open scoped Classical Topology

theorem Law.observed_div {A B : Type} [Fintype A] [Fintype B] (q : Law A)
    (T : Site → A → Law B) (O : Finset Site) (x : Site → B) (f g : A → ℝ) :
    (q.observed T O x).mean f / (q.observed T O x).mean g =
      q.mean (fun z => (∏ i ∈ O, (T i z).mass (x i)) * f z) /
        q.mean (fun z => (∏ i ∈ O, (T i z).mass (x i)) * g z) := by
  rw [observed, tilt_mean, tilt_mean,
    div_div_div_cancel_right₀ (q.mean_pos (fun z => Finset.prod_pos
      (fun i (_ : i ∈ O) => (T i z).positive (x i)))).ne']

namespace Allowed.Follows

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n m k : ℕ} {W : Allowed P s} {V : Allowed P (s*n)}
    {hn : 0 < n} {t : ℝ} {O J E S : Finset Site}
    {f : (↥J → P.menu.A) → ℝ} {g : (Site → P.menu.A) → ℝ}

theorem tilt_cost (W : Allowed P s) (a : P.menu.A) (x y : Site → P.menu.A)
    (ho : ((P.menu.rule V.slot).update hn t P.menu.mark).inputs O ⊆ J)
    (hk : k ≤ m) (hbox : box m ⊆ O)
    (hf : Reads (farSide J n m) f) (hc : ∀ i ∈ S, owner n i ∈ box k)
    (hg : Reads S g) (E : Finset Site) :
    let T := (P.menu.rule V.slot).update hn t P.menu.mark
    let q := (blockLaw W.copies ν.val J E y).observed (T.compile J a).law O x
    q.mean (fun z => f z * g (Update.fill J a z)) / q.mean f =
      weightedMean ν (fun σ => likelihood W.copies E y σ * W.cost hn t V.slot a O x f σ)
        (T.posteriorAt W.copies a (T.inputs (box k)) (box k) x g) := by
  intro T q
  unfold q weightedMean
  rw [Law.observed_div, blockLaw, conditioned_mean, conditioned_mean,
    div_div_div_cancel_right₀ (likelihood_integral_pos W.copies ν.val E y).ne']
  apply congrArg (· / _)
  apply integral_congr_ae
  refine .of_forall fun σ => ?_
  dsimp only
  rw [mul_assoc]
  exact congrArg (likelihood W.copies E y σ * ·)
    (pair_cost (W := W) (V := V) a x ho hk hbox hf hc hg σ)

theorem finite_tilt (h : W.Follows V hn t) (a : P.menu.A) (x y : Site → P.menu.A)
    (ho : ((P.menu.rule V.slot).update hn t P.menu.mark).inputs O ⊆ J)
    (he : Disjoint E (box (n*(m+2)))) (hk : k ≤ m) (hbox : box m ⊆ O)
    (hf : Reads (farSide J n m) f) (pf : ∀ z, 0 < f z)
    (hc : ∀ i ∈ S, owner n i ∈ box k) (hg : Reads S g) (bg : ∀ z, |g z| ≤ 1) :
    let T := (P.menu.rule V.slot).update hn t P.menu.mark
    let q := (blockLaw W.copies ν.val J E y).observed (T.compile J a).law O x
    |q.mean (fun z => f z * g (Update.fill J a z)) / q.mean f -
      q.mean (fun z => g (Update.fill J a z))| ≤ Reach.budget (k+1) (box m) (box m) := by
  intro T q
  have hc' := h.compare_cost a x y ho he hbox hf
    (g := fun _ => 1) (fun _ _ _ => rfl) pf (fun _ => zero_lt_one)
    ((P.menu.rule V.slot).local_posterior hn t P.menu.mark W.pos W.copies W.copies_sites a k x g)
    (T.posteriorAt_bound W.copies a _ _ _ bg)
  rw [← tilt_cost (V := V) W a x y ho hk hbox hf hc hg E,
    ← tilt_cost (V := V) W a x y ho hk hbox (f := fun _ => 1) (fun _ _ _ => rfl) hc hg E] at hc'
  simpa only [one_mul, Law.mean_const, div_one] using hc'

theorem region_tilt (h : W.Follows V hn t) (a : P.menu.A) (x y : Site → P.menu.A)
    (anchor : ↥J → P.menu.A)
    (ho : ((P.menu.rule V.slot).update hn t P.menu.mark).inputs O ⊆ J)
    (hj : box (n*(m+2)) ⊆ J) (hk : k ≤ m) (hbox : box m ⊆ O)
    (hf : Reads (farSide J n m) f) (pf : ∀ z, 0 < f z)
    (hc : ∀ i ∈ S, owner n i ∈ box k) (hg : Reads S g) (bg : ∀ z, |g z| ≤ 1) :
    let T := (P.menu.rule V.slot).update hn t P.menu.mark
    let q := (region W.conditional J y anchor).observed (T.compile J a).law O x
    |q.mean (fun z => f z * g (Update.fill J a z)) / q.mean f -
      q.mean (fun z => g (Update.fill J a z))| ≤ Reach.budget (k+1) (box m) (box m) := by
  intro T q
  let E := Outside.cube J
  have hl := W.limit.observed E y anchor (T.compile J a).law O x
  have h₁ := hl (fun z => f z * g (Update.fill J a z))
  have h₂ := hl f
  have h₃ := hl (fun z => g (Update.fill J a z))
  exact le_of_tendsto (((h₁.div h₂ (q.mean_pos pf).ne').sub h₃).abs) (.of_forall fun i =>
    h.finite_tilt a x y ho ((E.avoids i).mono_right hj) hk hbox hf pf hc hg bg)

end Allowed.Follows
end UniqueCFT.Report
end
