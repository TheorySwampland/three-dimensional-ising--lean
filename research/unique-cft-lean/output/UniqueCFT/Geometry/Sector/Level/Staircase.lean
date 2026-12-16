module

public import UniqueCFT.Geometry.Sector.Level.Raise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Exact cell decomposition of a finite staircase. The values on
the seams themselves are immaterial, subject to the same height band
and upper semicontinuity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

variable {H : (ℝ → ℝ) → ℝ} {a b c d z : ℝ} {F G : ℝ → ℝ} {A B : Set ℝ}

variable {ι : Type} {i : ι}

namespace Grid
variable (g : Grid ι)

variable [Fintype ι] {t u : ι → ℝ}

theorem upper (h : Laws H) (hc : 0 < c) (hf : Band c d F) (ht : ∀ i, t i ∈ Icc c d)
    (hF : g.Fits F t) (T : Finset ι) (h₀ : ∀ i ∉ T, t i = c) :
    cost H c F ≤ ∑ i ∈ T, g.price H c (t i) i := by
  classical
  induction T using Finset.strongInductionOn generalizing c F t with
  | _ T ih =>
    have hout : ∀ i ∉ T, ∀ x ∈ g.zone i, F x = c :=
      fun i hi x hx => (hF i x hx).trans (h₀ i hi)
    rcases T.eq_empty_or_nonempty with rfl | hne
    · have he : F ⊔ flat d = flat d := sup_eq_right.mpr (fun x => (hf.bounds x).2)
      have hr := g.raise h hc hf (right_mem_Icc.mpr hf.le) ∅ hout
      rw [he] at hr
      simpa [cost] using hr
    obtain ⟨j,hj,hmin⟩ := T.exists_min_image t hne
    let f i := max (t i) (t j)
    have hf' : ∀ i, f i ∈ Icc (t j) d :=
      fun i => ⟨le_max_right _ _, max_le (ht i).2 (ht j).2⟩
    have hm : g.Fits (F ⊔ flat (t j)) f := by
      intro i x hx
      rw [Pi.sup_apply,hF i x hx]
      rfl
    have hz : ∀ i ∉ T.erase j, f i = t j := by
      intro i hi
      by_cases h' : i = j
      · subst i
        exact max_self _
      have he : i ∉ T := fun ht' => hi (Finset.mem_erase.mpr ⟨h',ht'⟩)
      exact max_eq_right ((h₀ i he).trans_le (ht j).1)
    have hstep := ih (T.erase j) (Finset.erase_ssubset hj) (hc.trans_le (ht j).1)
      (raised_band hf (ht j)) hf' hm hz
    refine (g.raise h hc hf (ht j) T hout).trans ((add_le_add le_rfl hstep).trans_eq ?_)
    have he : ∑ i ∈ T.erase j, g.price H (t j) (f i) i =
        ∑ i ∈ T, g.price H (t j) (f i) i := by
      symm
      rw [← Finset.sum_erase_add _ _ hj, hz j (Finset.notMem_erase j T),g.price_self,add_zero]
    rw [he,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hf₁ : f i = t i := max_eq_left (hmin i hi)
    rw [hf₁]
    exact (g.price_add h hc ⟨(ht j).1,hmin i hi⟩ i).symm

theorem staircase (h : Laws H) (hc : 0 < c) (hf : Band c d F)
    (ht : ∀ i, t i ∈ Icc c d) (hF : g.Fits F t) :
    cost H c F = ∑ i, g.price H c (t i) i := by
  refine le_antisymm (g.upper h hc hf ht hF Finset.univ (by simp)) ?_
  have he := g.lower h hc (flat_band (left_mem_Icc.mpr hf.le)) hf
    (fun x => (hf.bounds x).1) Finset.univ t (fun i _ => ht i) (fun _ _ _ _ => rfl)
    (fun i _ x hx => (hF i x hx).ge)
  simpa only [cost,sub_self,zero_add] using he

theorem valuation (h : Laws H) (hc : 0 < c) (hf : Band c d F) (hg : Band c d G)
    (ht : ∀ i, t i ∈ Icc c d) (hu : ∀ i, u i ∈ Icc c d)
    (hF : g.Fits F t) (hG : g.Fits G u) :
    H F + H G = H (F ⊔ G) + H (F ⊓ G) := by
  have hj : ∀ i, (t ⊔ u) i ∈ Icc c d :=
    fun i => ⟨(ht i).1.trans le_sup_left,sup_le (ht i).2 (hu i).2⟩
  have hl : ∀ i, (t ⊓ u) i ∈ Icc c d :=
    fun i => ⟨le_inf (ht i).1 (hu i).1,inf_le_left.trans (ht i).2⟩
  have hJ : g.Fits (F ⊔ G) (t ⊔ u) :=
    fun i x hx => by rw [Pi.sup_apply,hF i x hx,hG i x hx,Pi.sup_apply]
  have hL : g.Fits (F ⊓ G) (t ⊓ u) :=
    fun i x hx => by rw [Pi.inf_apply,hF i x hx,hG i x hx,Pi.inf_apply]
  have he : cost H c F + cost H c G = cost H c (F ⊔ G) + cost H c (F ⊓ G) := by
    rw [g.staircase h hc hf ht hF,g.staircase h hc hg hu hG,
      g.staircase h hc (hf.sup hg) hj hJ,g.staircase h hc (hf.inf hg) hl hL,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.sup_apply,Pi.inf_apply]
    rcases le_total (t i) (u i) with hi | hi
    · rw [sup_eq_right.mpr hi, inf_eq_left.mpr hi,add_comm]
    rw [sup_eq_left.mpr hi,inf_eq_right.mpr hi]
  unfold cost at he
  linarith only [he]

end Grid

end UniqueCFT.Geometry.Sector.Level
end
