module

public import UniqueCFT.Geometry.Pulse.Short.Final
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Once the two phases have been paid, the common smaller pair lies
below both the starting pair and a strip of arbitrary prescribed
depth on the interior. The same estimate starting at the flat pair
will pay for the reverse comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

variable {a L m δ P C x : ℝ} {n N : ℕ} {i : Rails.GuardedPair a L} {f g : ℝ → ℝ}

theorem Track.covered (e : Track a L (Geometry.Pulse.Short.fraction n) m g)
    (hp : 0 ≤ P) (hc : 0 ≤ C) (he : C = reserve a (Geometry.Pulse.Short.fraction n) P)
    (hd : 0 < δ) (hδ : δ ≤ a) (hx : 2*δ ≤ depth L x)
    (hN : L ≤ (gauge e.diameter n N).reach) {z : ℝ}
    (h₁ : (endShift L (gauge e.diameter n 0).reach hd (mul_nonneg hc e.diameter.le)).val x ≤ z)
    (h₂ : ∀ j < N, let b := gauge e.diameter n j
      (e.shift b (edge_slope L b.reach) (mul_nonneg hc b.height_pos.le)).val x ≤ z) :
    target a (Geometry.Pulse.Short.fraction n) P (depth L x) ≤ z := by
  have hx' : 0 ≤ depth L x := by linarith only [hx,hd]
  have h₀ : 0 ≤ depth L (e.coord (e.coord.symm x)) := by
    rwa [OrderIso.apply_symm_apply]
  have hu := e.depth_upper h₀
  rw [OrderIso.apply_symm_apply] at hu
  have h : depth L (e.coord.symm x) ≤ 10*(gauge e.diameter n N).reach := by
    have h₃ := le_depth.mp (le_refl (depth L (e.coord.symm x)))
    linarith only [h₃.1,h₃.2,hN,(gauge e.diameter n N).positive]
  rcases band_cases e.diameter n N h with h | ⟨j,hj,hl,hr⟩
  · let b := gauge e.diameter n 0
    have hf := e.short_end hd hc b (hδ.trans b.reaches) hx h
    have ha : b.height = a := by simp [b,gauge]
    have hg : (endShift L b.reach hd (mul_nonneg hc e.diameter.le)).val x = C*b.height := by
      simpa only [ha] using hf
    rw [hg,he] at h₁
    exact le_trans (b.target_le hp hx' (by linarith only [h,hu,b.positive])) h₁
  · let b := gauge e.diameter n j
    have hf := h₂ j hj
    dsimp only at hf
    rw [e.late_full b hc hl hr,he] at hf
    exact (b.target_le hp hx' (by linarith only [hr,hu])).trans hf

namespace Tracks

variable (t : Tracks i.val (Geometry.Pulse.Short.fraction n) m) (hf : UnitSlope f) (hc : 0 ≤ C) (hd : 0 < δ)

def midway (N : ℕ) := Drop.run (Drop.run i (t.early hf) N) (t.late hc) N

def settle (N : ℕ) := (ends L i.val.pos n hc hd).move (t.midway hf hc N)

theorem midway_le (N : ℕ) : t.midway hf hc N ≤ i :=
  (Drop.run_le _ _ _).trans (Drop.run_le _ _ _)

theorem settle_le (N : ℕ) : t.settle hf hc hd N ≤ i :=
  ((ends L i.val.pos n hc hd).le _).trans (t.midway_le hf hc N)

theorem settle_late {j : ℕ} (hj : j < N) : t.settle hf hc hd N ≤ (t.late hc j).move i :=
  ((ends L i.val.pos n hc hd).le _).trans ((Drop.run_step _ _ hj).trans
    ((t.late hc j).mono (Drop.run_le _ _ _)))

theorem settle_ends (N : ℕ) : t.settle hf hc hd N ≤ (ends L i.val.pos n hc hd).move i :=
  (ends L i.val.pos n hc hd).mono (t.midway_le hf hc N)

theorem descend (hp : 0 ≤ P) (he : C = reserve a (Geometry.Pulse.Short.fraction n) P)
    (hδ : δ ≤ a) (hN : L ≤ (gauge i.val.pos n N).reach)
    (hx : 2*δ ≤ depth L x) :
    target a (Geometry.Pulse.Short.fraction n) P (depth L x) ≤ i.val.g x - (t.settle hf hc hd N).val.g x ∧
    target a (Geometry.Pulse.Short.fraction n) P (depth L x) ≤ (t.settle hf hc hd N).val.k x - i.val.k x := by
  have ha := t.settle_ends hf hc hd N
  constructor
  · apply t.top.covered hp hc he hd hδ hx hN
    · exact le_sub_comm.mpr (ha.1 x)
    · exact fun j hj => le_sub_comm.mpr ((t.settle_late hf hc hd hj).1 x)
  · apply t.bottom.covered hp hc he hd hδ hx hN
    · exact le_sub_iff_add_le'.mpr (ha.2 x)
    · exact fun j hj => le_sub_iff_add_le'.mpr ((t.settle_late hf hc hd hj).2 x)

theorem flat_interior (hp : 0 ≤ P) (he : C = reserve a (Geometry.Pulse.Short.fraction n) P)
    (hδ : δ ≤ a) (hN : L ≤ (gauge i.val.pos n N).reach)
    (hx : 2*δ ≤ depth L x) :
    (t.settle hf hc hd N).val.g x ≤ -P ∧ a+P ≤ (t.settle hf hc hd N).val.k x := by
  obtain ⟨hu,hl⟩ := t.descend hf hc hd hp he hδ hN hx
  have hh := t.top.endpoint (x := x) (by linarith only [hd,hx])
  have hv := t.bottom.endpoint (x := x) (by linarith only [hd,hx])
  rw [Rails.swap_g,Layer.lower] at hv
  unfold target at hu hl
  exact ⟨by linarith only [hu,(abs_le.mp hh).2], by linarith only [hl,(abs_le.mp hv).2]⟩

theorem below_flat (hp : 0 ≤ P) (he : C = reserve a (Geometry.Pulse.Short.fraction n) P)
    (hδ : δ ≤ a) (hm : 2*δ ≤ m) (hN : L ≤ (gauge i.val.pos n N).reach)
    {j : Rails.GuardedPair a L} (hg : j.val.g = (fun _ => 0)) (hk : j.val.k = (fun _ => a)) :
    t.settle hf hc hd N ≤ j := by
  have h (x : ℝ) : (t.settle hf hc hd N).val.g x ≤ 0 ∧
      a ≤ (t.settle hf hc hd N).val.k x := by
    rcases le_total (2*δ) (depth L x) with hx | hx
    · obtain ⟨hu,hl⟩ := t.flat_interior hf hc hd hp he hδ hN hx
      exact ⟨hu.trans (neg_nonpos.mpr hp),(le_add_of_nonneg_right hp).trans hl⟩
    · have hu := t.top.stationary x (hx.trans hm)
      have hl := t.bottom.stationary x (hx.trans hm)
      rw [Rails.swap_g,Layer.lower,sub_eq_zero] at hl
      exact ⟨((t.settle_le hf hc hd N).1 x).trans_eq hu,
        hl.trans_le ((t.settle_le hf hc hd N).2 x)⟩
  exact ⟨fun x => by rw [hg]; exact (h x).1,fun x => by rw [hk]; exact (h x).2⟩

end Tracks
end UniqueCFT.Geometry.Pulse.Short
end
