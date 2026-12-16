module

public import UniqueCFT.Lattice.Report.Polymer.LogCut
public import UniqueCFT.Lattice.Report.Polymer.LogPlane
public import UniqueCFT.Lattice.Report.Polymer.LogSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A rooted complex reading separated from the imaginary axis
has a controlled principal logarithm in a strictly weaker weight.
The new weight and budget depend only on the previous weight, norm
bound and positive lower bound. They work for every alphabet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.Controlled

open QFTModel.Ising3D Radial
open scoped Classical

variable {s t m C : ℝ} {N k : ℕ}

theorem relative_cut {A : Type} (hm : 0 < m) (ht : 1 < t) (hts : t < s)
    (hk : Cover 0 (around 0 N) k) (htk : t^k ≤ 2)
    (htail : (2*C*(t/s)^N) * (2*m⁻¹) ≤ 1/2)
    (a : A) {f : (Site → A) → ℂ} (h : Controlled s f C) (hl : ∀ x, m ≤ (f x).re) :
    Controlled t (fun x => (f (cut a N x))⁻¹) (2*m⁻¹) ∧
      ∃ g, Controlled t g (1/2) ∧ ∀ x, f x = f (cut a N x) * (1-g x) := by
  let z := fun x => f (cut a N x)
  have hu : Controlled t (fun x => (z x)⁻¹) (2*m⁻¹) := by
    refine cut_atom hk htk a (fun x => (f x)⁻¹) (by positivity) ?_
    intro x
    rw [norm_inv]
    exact (inv_le_inv₀ (hm.trans_le (lower_norm (hl x))) hm).mpr (lower_norm (hl x))
  have hv := ((h.tail ht hts a N).neg.mul hu (zero_le_one.trans ht.le)).mono htail
  refine ⟨hu,_,hv,fun x => ?_⟩
  have hp : z x ≠ 0 := Complex.ne_zero_of_re_pos (hm.trans_le (hl _))
  change f x = z x * (1 - (-(f x-z x)) * (z x)⁻¹)
  field_simp
  ring

theorem reciprocal (hs : 1 < s) (hm : 0 < m) (hc : 0 < C) :
    ∃ t : ℝ, 1 < t ∧ t < s ∧ ∀ (A : Type) (_a : A) (f : (Site → A) → ℂ),
      Controlled s f C → (∀ x, m ≤ (f x).re) → Controlled t (fun x => (f x)⁻¹) (4*m⁻¹) := by
  obtain ⟨t,N,k,ht,hts,hk,htk,he⟩ := choose_cut hs hm hc
  refine ⟨t,ht,hts,?_⟩
  intro A a f h hl
  obtain ⟨hu,g,hg,heq⟩ := relative_cut hm ht hts hk htk he a h hl
  refine Bound.divide (b := fun x (_ _ : Unit) => -g x)
    hu hg.neg ht.le (by norm_num) (by positivity) (by linarith) ?_
  intro x _ _
  have h₀ := Complex.ne_zero_of_re_pos (hm.trans_le (hl x))
  have h₁ := Complex.ne_zero_of_re_pos (hm.trans_le (hl (cut a N x)))
  change (1 + -g x) * (f x)⁻¹ = (f (cut a N x))⁻¹
  rw [← sub_eq_add_neg]
  field_simp
  linear_combination -(heq x)

theorem log_bound (hs : 1 < s) (hm : 0 < m) (hc : 0 < C) :
    ∃ t D : ℝ, 1 < t ∧ t < s ∧ 0 < D ∧ ∀ (A : Type) (_a : A) (f : (Site → A) → ℂ),
      Controlled s f C → (∀ x, m ≤ (f x).re) →
        Controlled t (fun x => Complex.log (f x)) D := by
  obtain ⟨t,N,k,ht,hts,hk,htk,he⟩ := choose_cut hs hm hc
  let B := |Real.log m| + |Real.log C| + Real.pi
  have hb : 0 < B := by unfold B; positivity
  refine ⟨t,2*B+1,ht,hts,by positivity,?_⟩
  intro A a f h hl
  obtain ⟨_,g,hg,heq⟩ := relative_cut hm ht hts hk htk he a h hl
  have hu := cut_atom hk htk a (fun x => Complex.log (f x)) hb.le
    (fun x => log_cost hm (hl x) (h.norm_le hs.le x))
  have hx : (fun x => Complex.log (f x)) =
      (fun x => Complex.log (f (cut a N x))) + fun x => Complex.log (1-g x) := by
    funext x
    rw [Pi.add_apply,heq x]
    exact log_remainder (hm.trans_le (hl _)) (hg.norm_le ht.le _)
  rw [hx]
  exact hu.add (hg.log_one_sub ht.le)

end UniqueCFT.Report.Polymer.Controlled
end
