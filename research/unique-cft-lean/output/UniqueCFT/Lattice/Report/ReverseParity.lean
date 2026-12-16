module

public import UniqueCFT.Lattice.Report.ReverseBound
public import UniqueCFT.Lattice.Report.Stationary

/-! Simultaneously reversing all observed letters and all sampled
letters leaves the finite posterior unchanged. The default filling
outside the sampled cells is kept fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D MeasureTheory Filter Radial
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {v : Weight} {C : ℝ} {f : (Site → P.menu.A) → ℝ}

theorem BoxBound.flip (hf : BoxBound v C f) :
    BoxBound v C (fun z => f (P.menu.flip ∘ z)) :=
  ⟨hf.nonneg,fun _ => hf.size _,fun m _ _ h =>
    hf.localize m _ _ (fun i hi => congrArg P.menu.flip (h i hi))⟩

namespace Allowed

variable (W : Allowed P s)

theorem array_parity (J : Finset Site) (z : ↥J → P.menu.A) :
    ((W.array J).law ν.val).mass (P.menu.flip ∘ z) =
      ((W.array J).law ν.val).mass z := by
  refine (((W.array J).locality (P.menu.flip ∘ z)).integral_reversal ν).symm.trans ?_
  exact integral_congr_ae (.of_forall fun σ =>
    Finset.prod_congr rfl fun j _ => W.copies_flip j.val σ (z j))

variable (hn : 0 < n) (t : ℝ) (i : P.menu.I) (a : P.menu.A)
    (O : Finset Site) (x : Site → P.menu.A)

theorem update_parity :
    let T := (P.menu.rule i).update hn t P.menu.mark
    let J := T.inputs O
    ∀ z : ↥J → P.menu.A, (T.compile J a).probability O (P.menu.flip ∘ x) (P.menu.flip ∘ z) =
      (T.compile J a).probability O x z := by
  intro T J z
  refine Finset.prod_congr rfl fun k hk => ?_
  have he : T.rule k (Update.fill J a (P.menu.flip ∘ z)) =
      T.rule k (P.menu.flip ∘ Update.fill J a z) := by
    refine T.local_rule _ _ _ fun l hl => ?_
    have hm : l ∈ J := T.subset_inputs hk hl
    simp [Update.fill,hm]
  change (T.rule k (Update.fill J a (P.menu.flip ∘ z))).mass (P.menu.flip (x k)) =
    (T.rule k (Update.fill J a z)).mass (x k)
  rw [he]
  exact (P.menu.rule i).block_flip n t P.menu.mark P.menu.odd
    (fun l => Update.fill J a z (Formula.offset n k l).val) (x k)

theorem back_parity (f : (Site → P.menu.A) → ℝ) :
    let T := (P.menu.rule i).update hn t P.menu.mark
    let J := T.inputs O
    W.back hn t i a O (P.menu.flip ∘ x) f =
      (((W.array J).law ν.val).observed (T.compile J a).law O x).mean
        (fun z => f (Update.fill J a (P.menu.flip ∘ z))) := by
  intro T J
  let e : Equiv.Perm (↥J → P.menu.A) := Function.Involutive.toPerm
    (fun z => P.menu.flip ∘ z) (fun z => funext fun j => P.menu.involutive (z j))
  let q := (W.array J).law ν.val
  let L := fun y => (T.compile J a).probability O y
  have he (z) : L (P.menu.flip ∘ x) (e z) = L x z := update_parity hn t i a O x z
  have hp (z) : q.mass (e z) = q.mass z := W.array_parity J z
  unfold back
  dsimp only
  rw [Law.observed,Law.observed,Law.tilt_mean,Law.tilt_mean]
  change q.mean (fun z => L (P.menu.flip ∘ x) z * f (Update.fill J a z)) /
    q.mean (L (P.menu.flip ∘ x)) = q.mean (fun z => L x z * f (Update.fill J a (e z))) /
    q.mean (L x)
  symm
  refine congrArg₂ (· / ·) (Fintype.sum_equiv e _ _ fun z => ?_)
    (Fintype.sum_equiv e _ _ fun z => ?_)
  · simp only [hp,he]
  · simp only [hp,he]

end Allowed
end UniqueCFT.Report
end
