module

public import UniqueCFT.Entropy.Pulse.Short.Measure
public import UniqueCFT.Entropy.Pulse.Short.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Upper payments at each width. Only the primary change involves the
length of the selected portion of a rail. All other contributions are
bounded independently of the path length at each fixed width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {R : ℝ}
    {r : RailSchedule N Ω R} {v : Vacuum Ω} {G : ℝ → ℝ}
    {L m δ U C : ℝ} {n : ℕ} {i j : Rails.GuardedPair (2*R) L} {f : ℝ → ℝ}

def quote {a ε : ℝ} (G : ℝ → ℝ) (b : Gauge a ε) (L U C : ℝ) :=
  if b.reach ≤ L then G b.width/b.width * (4*U+C*b.reach) else 0

namespace Budget

variable (b : Budget r v G) (t : Tracks i.val (fraction n) m) (hf : UnitSlope f)

include b in
theorem move_fee {ρ s : ℝ} (hp : 0 < ρ) (hs : 0 < s)
    (hd : ∃ n j : ℕ, ρ = (2*R)/2^n*2^j) (d : Drop L) (hji : j ≤ i)
    (hu : ∀ x ∈ tsupport d.top.val, Room i.val 128 ρ s x)
    (hl : ∀ x ∈ tsupport d.bottom.val, Room i.val.swap 128 ρ s x) :
    ((r.windows L).family v).cost (d.move j) j ≤ G ρ/(s*ρ) *
      ((∫ x, d.top.val x) + (∫ x, d.bottom.val x)) := by
  have h := b.bound hp hs hd (d.move j) j i (d.le j) hji
    (by rw [d.upper_diff]; exact hu) (by rw [d.lower_diff]; exact hl)
  simpa only [d.upper_growth,d.lower_growth,sub_sub_cancel,add_sub_cancel_left] using h

include b in
theorem early_fee (hu : 0 ≤ U) (ht : Narrow t.top f U) (hb : Narrow t.bottom (-f) U)
    (k : ℕ) (hj : j ≤ t.base hf k) :
    ((r.windows L).family v).cost ((t.early hf k).move j) j ≤
      quote G (gauge i.val.pos n k) L U 128 := by
  let g := gauge i.val.pos n k
  have hs := g.height_pos
  have hp := g.width_pos
  refine (b.move_fee hp hs ⟨n,k,rfl⟩ (t.early hf k) hj
    (fun _ => t.support_upper hf k hf hf.neg hs.le) (fun _ => t.support_lower hf k hf hf.neg hs.le)).trans ?_
  unfold quote
  change _ ≤ if g.reach ≤ L then G g.width/g.width * (4*U+128*g.reach) else 0
  by_cases h : g.reach ≤ L
  · rw [ite_eq_left h]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (band_integral t.top g hf hs.le hu ht) (band_integral t.bottom g hf.neg hs.le hu hb))
      (div_nonneg (b.nonneg _) (mul_pos hs hp).le)).trans_eq ?_
    field_simp
    ring
  · rw [ite_eq_right h]
    exact le_of_eq (by
      change G g.width/(g.height*g.width) *
        ((∫ x, (t.top.shift g hf hs.le).val x) + (∫ x, (t.bottom.shift g hf.neg hs.le).val x)) = _
      rw [band_off _ _ hf _ (lt_of_not_ge h),band_off _ _ hf.neg _ (lt_of_not_ge h),
        add_zero,mul_zero])

include b in
theorem late_fee (hc : 0 ≤ C) (k : ℕ) (hj : j ≤ t.base hf k) :
    ((r.windows L).family v).cost ((t.late hc k).move j) j ≤
      quote G (gauge i.val.pos n k) L 0 (192*C) := by
  let g := gauge i.val.pos n k
  have hs := g.height_pos
  have hp := g.width_pos
  have hm := mul_nonneg hc hs.le
  have he := edge_slope L g.reach
  refine (b.move_fee hp hs ⟨n,k,rfl⟩ (t.late hc k) hj
    (fun _ => t.support_upper hf k he he hm) (fun _ => t.support_lower hf k he he hm)).trans ?_
  unfold quote
  change _ ≤ if g.reach ≤ L then G g.width/g.width * (4*0+192*C*g.reach) else 0
  by_cases h : g.reach ≤ L
  · rw [ite_eq_left h]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (late_integral t.top g hm) (late_integral t.bottom g hm))
      (div_nonneg (b.nonneg _) (mul_pos hs hp).le)).trans_eq ?_
    field_simp
    ring
  · rw [ite_eq_right h]
    exact le_of_eq (by
      change G g.width/(g.height*g.width) *
        ((∫ x, (t.top.shift g he hm).val x) + (∫ x, (t.bottom.shift g he hm).val x)) = _
      rw [band_off _ _ he _ (lt_of_not_ge h),band_off _ _ he _ (lt_of_not_ge h),
        add_zero,mul_zero])

end Budget

def endFee (R : ℝ) (G : ℝ → ℝ) (n : ℕ) (C δ : ℝ) :=
  G δ / ((2*R)*δ) * (96*((2*R)*2^n)*(C*(2*R)))

theorem Budget.end_fee (b : Budget r v G) (t : Tracks i.val (fraction n) m)
    (hc : 0 ≤ C) (hd : 0 < δ) (hδ : δ ≤ (2*R)/2^n) (he : ∃ d : ℕ, δ = (2*R)/2^d)
    (hj : j ≤ i) :
    ((r.windows L).family v).cost ((Tracks.ends L i.val.pos n hc hd).move j) j ≤
      endFee R G n C δ := by
  have ha := i.val.pos
  have hl : δ ≤ 2*R := hδ.trans (div_le_self ha.le (one_le_pow₀ (by norm_num)))
  have hn : δ^2 ≤ (2*R)*fraction n*(2*R) := by
    refine (pow_le_pow_left₀ hd.le hδ 2).trans_eq ?_
    unfold fraction
    rw [div_pow,div_pow]
    ring
  obtain ⟨d,h⟩ := he
  refine (b.move_fee hd ha ⟨d,0,by rw [pow_zero,mul_one,h]⟩ (Tracks.ends L ha n hc hd) hj
    (fun x hx => t.first_room hd hl hn (end_closed hd (mul_nonneg hc ha.le) hx))
    (fun x hx => t.swap.first_room hd hl hn (end_closed hd (mul_nonneg hc ha.le) hx))).trans ?_
  have hu := end_integral (L := L) hd (gauge ha n 0).positive (mul_nonneg hc ha.le)
  refine (mul_le_mul_of_nonneg_left (add_le_add hu hu)
    (div_nonneg (b.nonneg _) (mul_pos ha hd).le)).trans_eq ?_
  simp only [endFee,Geometry.Pulse.Short.gauge,pow_zero,mul_one]
  ring

end UniqueCFT.Entropy.Pulse.Short
end
