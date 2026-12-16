module

public import UniqueCFT.Analysis.Rigidity.Ward.BoundaryControl
public import UniqueCFT.Analysis.Rigidity.Ward.RegulatedDiff
import Mathlib.Tactic.Abel

/-! Sum the local estimates over all marked positions. The same
correction both cancels the shell increments and leaves only a
removable error in the first-order Ward equation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter Set
open Profile (Config place Cutoff separation)

variable {ι E F W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {D S : F →L[ℝ] F} {J : ℝ → F →L[ℝ] F}
    {p Q : E →L[ℝ] F} {G : Kernel ι F W} {K : Kernel (Option ι) F W}
    {χ : Position → ℝ} {R r : ℝ} {w : F} {T : Set (Config ι)}

theorem Contact.defect {v : ι → F} (h : ∀ i, Contact T χ r D S J G K w v i)
    (hr : 0 < r) (Y : Velocity) :
    Removable T r (fun x n => Ward.defect Y χ D S G K w (logRadius r n) x v) := by
  have hb : Removable T r (∑ i, boundary Y χ r D S G K w v i) :=
    Removable.sum hr.le fun i _ => (h i).flux Y
  refine hb.congr hr.le fun x _ => ?_
  ext n
  simp only [Finset.sum_apply,boundary,Ward.defect,source,exp_logRadius hr,
    Finset.sum_add_distrib]

variable [Nontrivial ι] [CompleteSpace W]

theorem approximation_step (hK : RegularKernel K) (ht : TailKernel K) (hχ : Cutoff χ R)
    (hr : r ∈ Ioo 0 1) {n : ℕ} {x : Config ι}
    (hx : (R+1)*r^n < (separation ι).val x) (v : ι → E) :
    approximation χ r p Q J G K w (n+1) x v - approximation χ r p Q J G K w n x v =
      -∑ i, jump χ r J G K w (p ∘ v) i x n := by
  have he : ∀ y : ι → F, (1 : F →L[ℝ] F) ∘ y = y := fun _ => rfl
  have hi (A : F →L[ℝ] F) (i : ι) : insert 1 A (p ∘ v) i = slot A (p ∘ v) i := rfl
  simp only [approximation,response,corrected,exp_logRadius hr.1,he,hi,add_sub_add_right_eq_sub,
    jump,shell,nearby,Finset.sum_sub_distrib]
  rw [add_sub_add_comm,pow_succ' r,regulated_diff hK ht hχ (pow_pos hr.1 n) hx hr]
  abel

theorem Contact.limit {v : ι → E} (h : ∀ i, Contact T χ r D S J G K w (p ∘ v) i)
    (Q : E →L[ℝ] F) (hT : IsCompact T) (hδ : T ⊆ (separation ι).region)
    (hK : RegularKernel K) (ht : TailKernel K) (hχ : Cutoff χ R) (hr : r ∈ Ioo 0 1) :
    ∃ l : List ℝ, 1 ∉ l ∧ ∃ f : Config ι → W,
      TendstoUniformlyOn (fun n x =>
        average l (fun k => approximation χ r p Q J G K w k x v) n) f atTop T := by
  have hj : Removable T r (∑ i, jump χ r J G K w (p ∘ v) i) :=
    Removable.sum hr.1.le fun i _ => (h i).value
  refine Removable.primitive (u := fun y k => approximation χ r p Q J G K w k y v)
    ⟨hr.1.le,hr.2⟩ (hj.neg.eventuallyEq hr.1.le ?_)
  filter_upwards [separation_eventually hT hδ R hr] with n hn x hx
  simp only [Pi.neg_apply,Finset.sum_apply,difference_apply,one_smul,
    approximation_step hK ht hχ hr (hn x hx)]

end UniqueCFT.Rigidity.Ward
end
