module

public import UniqueCFT.Lattice.Report.Speed.Moving
public import UniqueCFT.Lattice.Report.ReverseBuffer
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A change of the output at the origin is the conditional mean of
a single local likelihood ratio. The scaled ratio stays in a common
closed subinterval of the positive reals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Real Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius_eq_zero)
open scoped Classical

theorem zero_box (j : ℕ) : (0 : Site) ∈ box j :=
  mem_box_iff_latticeRadius_le.mpr ((latticeRadius_eq_zero.mpr rfl).le.trans (Nat.zero_le _))

theorem surround_box (j : ℕ) : surround j = box j := by
  have h : around (0:Site) j = box j := by simp [around]
  rw [surround,h,Finset.insert_erase (zero_box _)]

namespace Update

variable {A : Type} [Fintype A] {ι : Site → Site} (T : Update ι A A)
    (m : ℝ) (c b : A)

def flipWeight (x : Site → A) : ℝ := m * ((T.rule 0 x).mass b / (T.rule 0 x).mass c)

theorem reads_flip : Reads (T.active 0) (T.flipWeight m c b) := by
  intro x y h
  rw [flipWeight,flipWeight,T.local_rule 0 x y h]

variable {m} {J S : Finset Site}

theorem flip_bound (hm : 0 < m) (h : ∀ x b, m ≤ (T.rule 0 x).mass b) (x : Site → A) :
    m * m ≤ T.flipWeight m c b x ∧ |T.flipWeight m c b x| ≤ 1 := by
  have hp := (T.rule 0 x).positive
  rw [flipWeight,abs_of_pos (mul_pos hm (div_pos (hp _) (hp _)))]
  refine ⟨mul_le_mul_of_nonneg_left (le_div_iff₀ (hp c) |>.mpr ?_) hm.le,?_⟩
  · exact (mul_le_of_le_one_right hm.le ((T.rule 0 x).le_one _)).trans (h x b)
  · rw [← mul_div_assoc,div_le_iff₀ (hp c),one_mul]
    exact (mul_le_of_le_one_right hm.le ((T.rule 0 x).le_one _)).trans (h x c)

theorem mean_flip (m : ℝ) (a : A) (hS : (0 : Site) ∈ S) (y : Site → A) (q : Law (↥J → A)) :
    (q.observed (T.compile J a).law S (Function.update y 0 c)).mean
      (fun x => T.flipWeight m c b (fill J a x)) =
      m * (q.mean ((T.compile J a).probability S (Function.update y 0 b)) /
        q.mean ((T.compile J a).probability S (Function.update y 0 c))) := by
  let L := T.compile J a
  have hr (x : ↥J → A) (v : A) :
      L.probability S (Function.update y 0 v) x =
        L.probability (S.erase 0) y x * (L.law 0 x).mass v := by
    rw [BlockRule.probability,← Finset.prod_erase_mul _ _ hS,Function.update_self]
    exact congrArg (· * (L.law 0 x).mass v)
      (Finset.prod_congr rfl fun i hi => congrArg (L.law i x).mass
        (Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _))
  rw [Law.observed,Law.tilt_mean,← mul_div_assoc,← Law.mean_const_mul]
  apply congrArg (· / _)
  apply congrArg q.mean
  funext x
  change L.probability S (Function.update y 0 c) x *
    (m * ((L.law 0 x).mass b / (L.law 0 x).mass c)) =
    m * L.probability S (Function.update y 0 b) x
  rw [hr,hr,mul_mul_mul_comm,mul_div_cancel₀ _ ((L.law 0 x).positive c).ne',
    mul_comm _ m,mul_assoc]

theorem log_flip (hm : 0 < m) (a : A) (hS : (0 : Site) ∈ S) (y : Site → A)
    (q : Law (↥J → A)) :
    log ((q.observed (T.compile J a).law S (Function.update y 0 c)).mean
      (fun x => T.flipWeight m c b (fill J a x))) =
      log m + (log (q.mean ((T.compile J a).probability S (Function.update y 0 b))) -
        log (q.mean ((T.compile J a).probability S (Function.update y 0 c)))) := by
  have hp (v : A) : 0 < q.mean ((T.compile J a).probability S (Function.update y 0 v)) :=
    q.mean_pos fun _ => Finset.prod_pos fun _ _ => Law.positive _ _
  rw [mean_flip _ _ _ _ _ hS,log_mul hm.ne' (div_pos (hp b) (hp c)).ne',
    log_div (hp b).ne' (hp c).ne']

end Update

namespace Allowed

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {W : Allowed P s} {Y : Allowed P (s*n)}
    {u : ℝ} {hn : 0 < n}

theorem Follows.back_flip (h : W.Follows Y hn u)
    (j : ℕ) (a c : P.menu.A) (x : Site → P.menu.A) :
    let T := (P.menu.rule Y.slot).update hn u P.menu.mark
    log (W.back hn u Y.slot a (box j) (Function.update x 0 c)
      (T.flipWeight P.menu.floor c (x 0))) = log P.menu.floor + Y.finiteQ j c x := by
  intro T
  have ht : T.Realizes W.copies Y.copies := h
  let J := T.inputs (box j)
  have hh (v : P.menu.A) :
      log (((W.array J).law ν.val).mean ((T.compile J a).probability (box j)
        (Function.update x 0 v))) = Y.logRecord (box j) (Function.update x 0 v) := by
    unfold logRecord
    rw [ht.probability ν.val a _ (Finset.Subset.refl _)]
    rfl
  rw [finiteQ,surround_box,← hh,← hh]
  exact T.log_flip c (x 0) P.menu.pos a (zero_box j) x ((W.array J).law ν.val)

end Allowed
end UniqueCFT.Report
end
