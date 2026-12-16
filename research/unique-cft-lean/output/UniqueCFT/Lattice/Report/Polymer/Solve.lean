module

public import UniqueCFT.Lattice.Report.Polymer.Restore
import Mathlib.Tactic.Linarith

/-! Nonvanishing and uniform locality for all finite complex posterior
marginals. Induct first on the open interactions. For each fixed
choice of gates, the unknown one-site estimate enters linearly via
the first sample on the ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

variable {ι : Type} {U V : Finset ι}

namespace Gate
open Density

variable {G : ι → Gate A H} {w : Density A H}

def Valid (G : ι → Gate A H) (U : Finset ι) :=
  ∀ j ∈ U, ∀ a x, (G j).value a x + 1 ≠ 0

omit [∀ i, Fintype (H i)] in
private theorem smaller (G : ι → Gate A H) (U : Finset ι) (i : Site)
    (h : (touched G U (around i 3)).Nonempty) :
    U \ touched G U (around i 3) ⊂ U := by
  obtain ⟨j,hj⟩ := h
  refine ⟨Finset.sdiff_subset,?_⟩
  intro hs
  exact (Finset.mem_sdiff.mp (hs (Finset.mem_filter.mp hj).1)).2 hj

omit [∀ i, Fintype (H i)] in
private theorem contact (G : ι → Gate A H) (U : Finset ι) (i : Site) :
    ∀ j ∈ touched G U (around i 3), ¬ Disjoint (G j).sites (around i 3) :=
  fun _ hj => (Finset.mem_filter.mp hj).2

omit [∀ i, Fintype (H i)] in
private theorem off (G : ι → Gate A H) (U : Finset ι) (I : Finset Site) (i : Site) :
    Independent (cavity I i) (active G (U \ touched G U (around i 3))) :=
  (outside G U _).mono fun _ hj =>
    mem_around.mpr ((mem_around.mp (Finset.mem_inter.mp hj).2).trans (by decide))

omit [∀ i, Fintype (H i)] in
private theorem split (G : ι → Gate A H) (U : Finset ι) (w : Density A H) (i : Site) :
    w * active G U =
      w * active G (U \ touched G U (around i 3)) * active G (touched G U (around i 3)) := by
  rw [mul_assoc,← active_split (V := touched G U (around i 3)) G (Finset.filter_subset _ U)]

private theorem live_induction (h : Reference w J) (hl : Light G U) (hv : Valid G U)
    (hsub : ∀ V ⊂ U, Regular (w * active G V) J radius budget)
    (hi : I ⊆ J) : Live (w * active G U) I := by
  by_cases ht : ∃ i ∈ I, (touched G U (around i 3)).Nonempty
  · obtain ⟨i,_,ht⟩ := ht
    have hg := (hsub _ (smaller G U i ht)).mono hi
    rw [split G U w i]
    exact restore_live G hg (contact _ _ _) (hl i)
  have hh : Independent I (active G U) := by
    intro a x y he
    apply active_supported G U a a x y (fun _ _ => rfl)
    intro i hi
    obtain ⟨j,hj,he'⟩ := Finset.mem_biUnion.mp hi
    apply he
    intro hx
    have hx' : i ∈ around i 3 := mem_around.mpr (by
      rw [sub_self,ConstructiveQFT.Model.Ising3D.ScalingLimit.latticeRadius_eq_zero.mpr rfl]
      decide)
    exact ht ⟨i,hx,j,Finset.mem_filter.mpr ⟨hj,Finset.not_disjoint_iff.mpr ⟨i,he',hx'⟩⟩⟩
  intro a x
  change total I (fun z => w a z * active G U a z) x ≠ 0
  rw [total_factor _ _ (hh a)]
  exact mul_ne_zero (h.live I hi a x)
    (Finset.prod_ne_zero_iff.mpr fun j hj => hv j hj a x)

private theorem field_induction (h : Reference w J) (hl : Light G U)
    (hsub : ∀ V ⊂ U, Regular (w * active G V) J radius budget)
    (u : HiddenState H) (hi : I ⊆ J) (hv : Live (w * active G U) I)
    (he : ∀ i ∈ I, Regular (w * active G U) (I.erase i) radius budget)
    (hd : budget ≤ D) (hc : Control (w * active G U) I radius D) :
    Control (w * active G U) I radius (budget + (D-budget)/2) := by
  intro i hi'
  by_cases ht : (touched G U (around i 3)).Nonempty
  · have hg := (hsub _ (smaller G U i ht)).mono hi
    rw [split G U w i]
    refine (restore_bound G hg (contact _ _ _) (hl i) hi' ?_).mono
      (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hd) (by norm_num)))
    exact h.leading (u := u) hi hi' (off G U I i) (hg.live _ (Finset.Subset.refl _))
      (fun _ _ => hg.mono (Finset.erase_subset _ _))
      (hg.fields _ (Finset.Subset.refl _)) budget_gt.le
  have he' := off G U I i
  rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.sdiff_empty] at he'
  exact (h.leading (u := u) hi hi' he' hv he hc (budget_gt.le.trans hd)).mono (leading_step hd)

theorem regular [Fintype A] (o : A) (u : HiddenState H) (hs : Supported S w)
    (h : Reference w J) (hl : Light G U) (hv : Valid G U) :
    Regular (w * active G U) J radius budget := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have hsub (V : Finset ι) (hV : V ⊂ U) : Regular (w * active G V) J radius budget :=
      ih V hV (hl.mono hV.1) (fun j hj => hv _ (hV.1 hj))
    have hlive (I) (hi : I ⊆ J) := live_induction h hl hv hsub hi
    refine ⟨hlive,?_⟩
    intro I hi
    induction I using Finset.strongInductionOn with
    | _ I hind =>
      refine (hs.product (active_supported G U)).bootstrap o u ?_
      intro D hd hc
      refine field_induction h hl hsub u hi (hlive I hi) ?_ hd hc
      intro i hi'
      have hsub' := (Finset.erase_subset i I).trans hi
      refine ⟨fun T hT => hlive T (hT.trans hsub'),?_⟩
      intro T hT
      exact hind T (Finset.ssubset_of_subset_of_ssubset hT (Finset.erase_ssubset hi'))
        (hT.trans hsub')

end Gate

end UniqueCFT.Report.Polymer
end
