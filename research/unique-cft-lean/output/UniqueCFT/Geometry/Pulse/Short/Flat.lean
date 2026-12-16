module

public import UniqueCFT.Geometry.Pulse.Short.Recovery
public import UniqueCFT.Geometry.Pulse.Short.Narrow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The reverse estimate uses the very same changes, starting on a
straight strip. Its reference tracks are the identity maps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

variable {a ε L m : ℝ} {g : ℝ → ℝ}

def flatTrack (ha : 0 < a) (he : 0 < ε) (he' : ε ≤ 1) (hm : 0 < m)
    (hg : g = fun _ => 0) : Track a L ε m g where
  coord := OrderIso.refl ℝ
  diameter := ha
  fraction := he
  slow := he'
  shoulder := hm
  stationary := fun y _ => congrFun hg y
  start := rfl
  finish := rfl
  bounds {p q} h :=
    ⟨mul_le_of_le_one_left (sub_nonneg.mpr h) he',
      le_mul_of_one_le_left (sub_nonneg.mpr h) one_le_two⟩
  tangent x := by
    refine ⟨0,fun y => ?_⟩
    rw [hg]
    simp only [sub_self,mul_zero,zero_mul,abs_zero]
    positivity
  remote x y _ := by rw [hg]; simp only [abs_zero]; positivity

def flatTracks (j : Rails.GuardedPair a L) (hg : j.val.g = fun _ => 0)
    (hk : j.val.k = fun _ => a) (he : 0 < ε) (he' : ε ≤ 1) (hm : 0 < m) :
    Tracks j.val ε m where
  top := flatTrack j.val.pos he he' hm hg
  bottom := flatTrack j.val.pos he he' hm (by funext x; rw [Rails.swap_g,Layer.lower,hk,sub_self])
  gap p q := by
    change _ ≤ j.val.k q - j.val.g p + (p-q)^2/a
    rw [hg,hk,sub_zero]
    exact add_le_add (by linarith only [j.val.pos]) (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (sq_nonneg _) he') j.val.pos.le)

namespace Tracks

variable {n N : ℕ} {i j : Rails.GuardedPair a L} {C δ : ℝ} {f : ℝ → ℝ}

/-- The same final payment from the straight strip dominates the
absolute displacement of either original rail. -/
theorem reverse (t : Tracks i.val (fraction n) m) (u : Tracks j.val (fraction n) m)
    (hf : UnitSlope f) (hc : 0 ≤ C) (hd : 0 < δ)
    (he : C = reserve a (fraction n) 0) (hδ : δ ≤ a) (hm : 2*δ ≤ m)
    (hN : L ≤ (gauge j.val.pos n N).reach)
    (hg : j.val.g = (fun _ => 0)) (hk : j.val.k = (fun _ => a)) :
    u.settle hf hc hd N ≤ i := by
  have h (x : ℝ) : (u.settle hf hc hd N).val.g x ≤ i.val.g x ∧
      i.val.k x ≤ (u.settle hf hc hd N).val.k x := by
    rcases le_total (2*δ) (depth L x) with hx | hx
    · obtain ⟨h₁,h₂⟩ := u.descend hf hc hd le_rfl he hδ hN hx
      have hh := t.top.endpoint (x := x) (by linarith only [hd,hx])
      have hv := t.bottom.endpoint (x := x) (by linarith only [hd,hx])
      rw [Rails.swap_g,Layer.lower] at hv
      rw [hg] at h₁
      rw [hk] at h₂
      unfold target at h₁ h₂
      exact ⟨by linarith only [h₁,(abs_le.mp hh).1],by linarith only [h₂,(abs_le.mp hv).1]⟩
    · have h₁ := t.top.stationary x (hx.trans hm)
      have h₂ := t.bottom.stationary x (hx.trans hm)
      rw [Rails.swap_g,Layer.lower,sub_eq_zero] at h₂
      have h₃ := (u.settle_le hf hc hd N).1 x
      have h₄ := (u.settle_le hf hc hd N).2 x
      rw [hg] at h₃
      rw [hk] at h₄
      exact ⟨h₃.trans_eq h₁.symm,h₂.symm.trans_le h₄⟩
  exact ⟨fun x => (h x).1,fun x => (h x).2⟩

end Tracks
end UniqueCFT.Geometry.Pulse.Short
end
