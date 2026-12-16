module

public import UniqueCFT.Geometry.Pulse.Short.Chain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the end of the primary retreat a larger downward shift is paid
only on dyadic bands near the two endpoints. The bands overlap on
purpose, so a point is covered by one full plateau. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Set

variable {a ε L δ m x P C D : ℝ} {n : ℕ} {g : ℝ → ℝ} {i : Rails.GuardedPair a L}

def reserve (a ε P : ℝ) := P/a + 4000/ε^2

theorem reserve_pos (ha : 0 < a) (he : 0 < ε) (hp : 0 ≤ P) : 0 < reserve a ε P := by
  unfold reserve
  positivity

def target (a ε P d : ℝ) := P + (2/(a*ε)*d^2+d)

namespace Gauge

theorem target_le (b : Gauge a ε) (hp : 0 ≤ P) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 40*b.reach) :
    target a ε P d ≤ reserve a ε P*b.height := by
  have he := b.fraction
  have ha := b.diameter
  have h₀ : P ≤ P/a*b.height := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    exact mul_le_mul_of_nonneg_left b.high hp
  have h₁ : 2/(a*ε)*d^2 ≤ 3200/ε^2*b.height := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hu 2)
      (div_nonneg zero_le_two (mul_pos ha he).le)).trans_eq ?_
    field_simp
    linarith only [b.eq_height]
  have h₂ : b.reach ≤ b.height/ε^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos he)]
    have hh := mul_le_mul_of_nonneg_right b.slow (mul_pos he b.positive).le
    linarith only [hh,b.ratio,b.narrow]
  unfold target reserve
  rw [add_mul]
  rw [div_mul_eq_mul_div (3200:ℝ),mul_div_assoc] at h₁
  rw [div_mul_eq_mul_div (4000:ℝ),mul_div_assoc]
  linarith only [h₀,h₁,h₂,hu,b.positive]

end Gauge

def edge (L D p : ℝ) := depth L p - 20*D

theorem edge_slope (L D : ℝ) : UnitSlope (edge L D) :=
  (show UnitSlope (depth L) from depth_lip L).sub_const _

def endGate (L D δ M x : ℝ) :=
  gate δ M (min (depth L x-δ) (24*D-depth L x))

def endShift (L D : ℝ) (hd : 0 < δ) {M : ℝ} (hm : 0 ≤ M) : Shift L where
  val := endGate L D δ M
  nonneg _ := gate.nonneg hd hm _
  lip := by
    have hu : UnitSlope (depth L) := depth_lip L
    exact ⟨M/δ,fun x y => (gate.lip hd hm _ _).trans
      (mul_le_mul_of_nonneg_left (((hu.sub_const δ).min (hu.const_sub (24*D))) x y)
        (div_nonneg hm hd.le))⟩
  near := ⟨δ,hd,fun _ h => gate.zero hd _ (min_le_of_left_le (sub_nonpos.mpr h))⟩

theorem end_inside (hd : 0 < δ) {M : ℝ} (hm : 0 ≤ M)
    (hx : (endShift L D hd hm).val x ≠ 0) : δ < depth L x ∧ depth L x < 24*D :=
  ⟨lt_of_not_ge fun h => hx (gate.zero hd _ (min_le_of_left_le (sub_nonpos.mpr h))),
    lt_of_not_ge fun h => hx (gate.zero hd _ (min_le_of_right_le (sub_nonpos.mpr h)))⟩

theorem end_closed (hd : 0 < δ) {M : ℝ} (hm : 0 ≤ M)
    (hx : x ∈ tsupport (endShift L D hd hm).val) : δ ≤ depth L x :=
  closure_minimal (fun x h => (end_inside hd hm (D := D) (L := L) (x := x) h).1.le)
    (isClosed_le continuous_const (by unfold depth; fun_prop) :
      IsClosed {x | δ ≤ depth L x}) hx

namespace Tracks

variable (t : Tracks i.val (fraction n) m)

def late (hc : 0 ≤ C) (j : ℕ) : Drop L :=
  let b := gauge i.val.pos n j
  t.pay b (edge_slope L b.reach) (edge_slope L b.reach) (mul_nonneg hc b.height_pos.le)

def ends (L : ℝ) (ha : 0 < a) (n : ℕ) (hc : 0 ≤ C) (hd : 0 < δ) : Drop L :=
  let w := endShift L (gauge ha n 0).reach hd (mul_nonneg hc ha.le)
  ⟨w,w⟩

end Tracks

theorem band_cases (ha : 0 < a) (n N : ℕ) {d : ℝ} (h : d ≤ 10*(gauge ha n N).reach) :
    d ≤ 10*(gauge ha n 0).reach ∨
      ∃ j < N, 10*(gauge ha n j).reach ≤ d ∧ d ≤ 20*(gauge ha n j).reach := by
  induction N with
  | zero => exact Or.inl h
  | succ N ih =>
    rcases le_total d (10*(gauge ha n N).reach) with h' | h'
    · exact (ih h').imp_right fun ⟨j,hj,hu⟩ => ⟨j,Nat.lt_succ_of_lt hj,hu⟩
    rw [gauge_succ] at h
    exact Or.inr ⟨N,Nat.lt_succ_self _,h',by simp only [Gauge.next] at h; linarith only [h]⟩

namespace Track

variable (e : Track a L ε m g)

theorem late_full (b : Gauge a ε) (hc : 0 ≤ C)
    (hl : 10*b.reach ≤ depth L (e.coord.symm x))
    (hu : depth L (e.coord.symm x) ≤ 20*b.reach) :
    (e.shift b (edge_slope L b.reach) (mul_nonneg hc b.height_pos.le)).val x =
      C*b.height := by
  apply window_full b.positive
  · linarith only [hl,b.positive]
  · unfold edge
    linarith only [hu,b.positive]

theorem short_end (hd : 0 < δ) (hc : 0 ≤ C) (b : Gauge a ε) (hδ : δ ≤ b.reach)
    (hl : 2*δ ≤ depth L x) (hu : depth L (e.coord.symm x) ≤ 10*b.reach) :
    (endShift L b.reach hd (mul_nonneg hc b.height_pos.le)).val x = C*b.height := by
  have hx : 0 ≤ depth L (e.coord (e.coord.symm x)) := by
    rw [OrderIso.apply_symm_apply]
    linarith only [hl,hd]
  have he := e.depth_upper hx
  rw [OrderIso.apply_symm_apply] at he
  exact gate.full hd _ (le_min (by linarith only [hl]) (by linarith only [hu,hδ,he,hd]))

end Track

end UniqueCFT.Geometry.Pulse.Short
end
