module

public import UniqueCFT.Lattice.Report.Polymer.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split any allowed physical cell law into two strictly positive
stages. The displayed law is unchanged. This provides the auxiliary
variables needed by the polymer estimate without assuming the
instrument was produced by a previous block step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Set Mixing
open Entropy (Pattern readPattern)
open scoped Classical

namespace Private

variable {A : Type} [Fintype A] {δ : ℝ}

def channel (q : Law A) (hδ : δ ∈ Ioo 0 1) (x : A) : Law A where
  mass b := δ * q.mass b + if x = b then 1-δ else 0
  positive b := add_pos_of_pos_of_nonneg (mul_pos hδ.1 (q.positive b))
    (by split <;> linarith only [hδ.2])
  total := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,q.total]
    simp

def coins (p q : Law A) (hδ : δ ∈ Ioo 0 1) (h : ∀ b, δ < p.mass b) : Law A where
  mass b := (p.mass b - δ*q.mass b)/(1-δ)
  positive b := div_pos (sub_pos.mpr
    ((mul_le_of_le_one_right hδ.1.le (q.le_one b)).trans_lt (h b))) (sub_pos.mpr hδ.2)
  total := by
    rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,q.total,p.total,mul_one,
      div_self (sub_pos.mpr hδ.2).ne']

theorem bind (p q : Law A) (hδ : δ ∈ Ioo 0 1) (h : ∀ b, δ < p.mass b) :
    (coins p q hδ h).bind (channel q hδ) = p := by
  ext b
  let m := coins p q hδ h
  change (∑ x, m.mass x * (δ*q.mass b + if x = b then 1-δ else 0)) = p.mass b
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,m.total,one_mul,
    mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change δ*q.mass b + (p.mass b - δ*q.mass b)/(1-δ)*(1-δ) = _
  rw [div_mul_cancel₀ _ (sub_pos.mpr hδ.2).ne',add_sub_cancel]

end Private

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} (W : Allowed P D)

def spinLaw (i : Site) (y : Pattern (Seam.cell D i)) :=
  (W.copies i).kernel (extendSpin _ y)

theorem spinLaw_eq (i : Site) (σ : SpinConfiguration) :
    spinLaw W i (readPattern _ σ) = (W.copies i).kernel σ := by
  apply Instrument.kernel_eq
  intro x hx
  simp [extendSpin,readPattern,W.copies_sites i hx]

theorem spinLaw_lower (i : Site) (y : Pattern (Seam.cell D i)) (b : P.menu.A) :
    P.menu.floor/2 ≤ (spinLaw W i y).mass b := W.lower _ _

theorem exists_hidden : Nonempty (Hidden W) := by
  let δ := min (P.menu.floor/4) (1/2)
  have hd : δ ∈ Ioo (0:ℝ) 1 := by
    have := P.menu.pos
    exact ⟨lt_min (by positivity) (by norm_num),(min_le_right _ _).trans_lt (by norm_num)⟩
  let q := (W.copies 0).kernel (fun _ => false)
  have hh (i : Site) (x : Pattern (Seam.cell D i)) (b : P.menu.A) :
      δ < (spinLaw W i x).mass b :=
    (min_le_left _ _).trans_lt ((by linarith only [P.menu.pos] :
      P.menu.floor/4 < P.menu.floor/2).trans_le (spinLaw_lower W i x b))
  refine ⟨{ A := fun _ => P.menu.A
            coins := fun i y => Private.coins (spinLaw W i y) q hd (hh i y)
            report := fun _ => Private.channel q hd
            identity := ?_ }⟩
  intro i σ
  rw [Private.bind,spinLaw_eq]

end UniqueCFT.Report.Polymer
end
