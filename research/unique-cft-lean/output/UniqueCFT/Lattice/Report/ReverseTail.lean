module

public import UniqueCFT.Lattice.Report.ReverseIdentity
public import UniqueCFT.Lattice.Report.ReverseLocal
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Geometric loss of dependence on the distant coarse letters for a
local fine observable, uniformly in all allowed input channels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D MeasureTheory Mixing Response.Block
open Instrument (likelihood likelihood_positive likelihood_integral_pos)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n m k : ℕ} {O O' S : Finset Site} {x y : Site → P.menu.A}

namespace Allowed

variable (W : Allowed P s)

theorem spin_tail (hO : box m ⊆ O) (hO' : box m ⊆ O')
    (hxy : ∀ j ∈ box m, x j = y j) {f : SpinConfiguration → ℝ}
    (hf : SpinLocal ((box k).biUnion (Seam.cell s)) f) (hg : ∀ σ, |f σ| ≤ 1) :
    |weightedMean ν (likelihood W.copies O x) f -
      weightedMean ν (likelihood W.copies O' y) f| ≤
      Reach.budget k (box m) (box m) := by
  let L (i : Site) (σ : SpinConfiguration) := ((W.copies i).kernel σ).mass (y i)
  have he (z : Site → P.menu.A) (U : Finset Site) (hz : ∀ i ∈ box m, z i = y i)
      (hu : box m ⊆ U) :
      (fun σ => likelihood W.copies (U \ box m) z σ * factors (box m) L σ) =
        likelihood W.copies U z := by
    funext σ
    have hm : factors (box m) L σ = likelihood W.copies (box m) z σ :=
      Finset.prod_congr rfl fun i hi => congrArg ((W.copies i).kernel σ).mass (hz i hi).symm
    rw [hm, likelihood, likelihood, likelihood, Finset.prod_sdiff hu]
  have hx := he x O hxy hO
  have hy := he y O' (fun _ _ => rfl) hO'
  have hr : Reach.Ready ν (s:ℝ)⁻¹ P.r s k (Reach.rate/196) (box m) (box m) L :=
    Reach.Ready.initial (fun i _ => W.admissible.locality i (y i))
      (fun i _ σ => (((W.copies i).kernel σ).positive _).le)
      (fun i _ _ => W.admissible i (y i))
  have := W.pos
  rw [← hx, ← hy]
  exact Reach.explore (by positivity) (inv_mul_cancel₀ (by positivity)) P.positive
    (P.width.trans (P.buffer.trans P.inside)) (by have := Reach.rate_pos; positivity)
    W.applies.2.1 hr (Instrument.outside_union O O' (box m) s)
    ((W.admissible.likelihood _ x).mono Finset.subset_union_left)
    ((W.admissible.likelihood _ y).mono Finset.subset_union_right)
    (fun _ => (likelihood_positive _ _ _ _).le) (fun _ => (likelihood_positive _ _ _ _).le)
    (by rw [hx]; exact likelihood_integral_pos _ _ _ _)
    (by rw [hy]; exact likelihood_integral_pos _ _ _ _) hf hg

variable {W} {V : Allowed P (s*n)} {hn : 0 < n} {t : ℝ}
    {f : (Site → P.menu.A) → ℝ}

/-- The ordinary finite Bayes rule for the legal step. Only the fine
cells read by the observed outputs are sampled. -/
def back (W : Allowed P s) (hn : 0 < n) (t : ℝ) (i : P.menu.I) (a : P.menu.A)
    (O : Finset Site) (y : Site → P.menu.A) (f : (Site → P.menu.A) → ℝ) : ℝ :=
  let T := (P.menu.rule i).update hn t P.menu.mark
  let J := T.inputs O
  (((W.array J).law ν.val).observed (T.compile J a).law O y).mean
    (fun x => f (Update.fill J a x))

theorem Follows.reverse (h : W.Follows V hn t) (a : P.menu.A)
    (hO : box k ⊆ O) (hc : ∀ i ∈ S, owner n i ∈ box k)
    (hf : Reads S f) (x : Site → P.menu.A) :
    let T := (P.menu.rule V.slot).update hn t P.menu.mark
    W.back hn t V.slot a O x f = weightedMean ν (likelihood V.copies O x)
      (T.posteriorAt W.copies a (T.inputs (box k)) (box k) x f) := by
  intro T
  have hs : S ⊆ T.inputs (box k) :=
    fun j hj => ((P.menu.rule V.slot).mem_inputs hn t P.menu.mark _ _).mpr (hc j hj)
  have hg : T.Realizes W.copies V.copies := h
  refine (hg.reverse ν a hO (Finset.Subset.refl _) hc hf x).trans ?_
  exact congrArg (weightedMean ν (likelihood V.copies O x))
    (funext (T.project W.copies a (T.inputs_mono hO) hs (Finset.Subset.refl _) hf x))

theorem Follows.back_tail (h : W.Follows V hn t) (a : P.menu.A) (hk : k ≤ m)
    (hO : box m ⊆ O) (hO' : box m ⊆ O') (hxy : ∀ j ∈ box m, x j = y j)
    (hc : ∀ i ∈ S, owner n i ∈ box k) (hf : Reads S f) (hg : ∀ z, |f z| ≤ 1) :
    |W.back hn t V.slot a O x f - W.back hn t V.slot a O' y f| ≤
      Reach.budget (k+1) (box m) (box m) := by
  have hb : box k ⊆ box m := fun _ hi => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hi).trans hk)
  let F := P.menu.rule V.slot
  let T := F.update hn t P.menu.mark
  rw [h.reverse a (hb.trans hO) hc hf, h.reverse a (hb.trans hO') hc hf,
    T.posteriorAt_congr W.copies a (T.inputs (box k)) (O := box k)
      (x := x) (y := y) (fun i hi => hxy i (hb hi)) f]
  exact V.spin_tail hO hO' hxy
    (F.local_posterior hn t P.menu.mark W.pos W.copies W.copies_sites a k y f)
    (T.posteriorAt_bound W.copies a _ _ _ hg)

end Allowed
end UniqueCFT.Report
end
