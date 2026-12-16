module

public import UniqueCFT.Lattice.Collision.ModulusEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Products of predicted labels and pointwise bounds on their changes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open QFTInfra.Foundation Mixing Contact Overlap

variable {n t : ℕ} {M δ : ℝ}

private theorem abs_prod_le (u : Fin n → ℝ) (hu : ∀ i, |u i| ≤ M) (S : Finset (Fin n)) :
    |∏ i ∈ S, u i| ≤ M ^ S.card := by
  rw [Finset.abs_prod]
  simpa only [Finset.prod_const] using
    (Finset.prod_le_prod₀ (s := S) (fun i _ => abs_nonneg (u i)) (fun i _ => hu i))

private theorem abs_prod_sub_le (u v : Fin n → ℝ) (hu : ∀ i, |u i| ≤ M)
    (hv : ∀ i, |v i| ≤ M) (hd : ∀ i, |u i - v i| ≤ M * δ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (S : Finset (Fin n)) :
    |(∏ i ∈ S, u i) - ∏ i ∈ S, v i| ≤ S.card * M ^ S.card * δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    rw [show u i * (∏ j ∈ S, u j) - v i * ∏ j ∈ S, v j =
      u i * ((∏ j ∈ S, u j) - ∏ j ∈ S, v j) + (u i - v i) * ∏ j ∈ S, v j by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (hu i) ih (abs_nonneg _) hM)
      (mul_le_mul (hd i) (abs_prod_le v hv S) (abs_nonneg _) (by positivity))).trans_eq ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

variable {D : Finset Site} {R r w : ℝ} {V : Set (Point 2)} {p : Test D}
    {ν : CriticalState} {x y : Fin n → Point 2}

/-- Use the boxes belonging to `x` for every nearby `y`. Both products
can now be compared on the same boundary configurations. -/
theorem Resolution.product (h : Resolution R w t) (hp : LocalLaw D R V p) (hr : w ≤ r)
    (hx : x ∈ interior V n r) (hxy : dist x y ≤ w / 256) (ν : CriticalState) :
    weightedMoment p 1 (field ν D R) y =
      ∑ σ, p σ * ∏ i, predict D (evenSite R (x i)) t (read ν D R (y i)) σ := by
  have hl (i : Fin n) : SpinLocal (inside D (evenSite R (x i)) t) (read ν D R (y i)) := by
    intro σ τ he
    exact congrArg (_ * ·)
      (spin_local D ((h.close hxy i).trans (Nat.div_le_self _ _)) σ τ he)
  simpa only [weightedMoment, Pi.one_apply, mul_one, read] using
    hp.replace_product (h.contained hr hx) (h.separated hr hx) hl

namespace InteriorEstimate

variable (c : InteriorEstimate ν)

private theorem one_label (h : Resolution R w t) (hp : LocalLaw D R V p) (hr : w ≤ r)
    (hx : x ∈ interior V n r) (hxy : dist x y ≤ w / 256) (i : Fin n) (σ : ↥D → Bool) :
    let U := predict D (evenSite R (x i)) t (read ν D R (x i)) σ
    let W := predict D (evenSite R (x i)) t (read ν D R (y i)) σ
    |U| ≤ c.base w ∧ |W| ≤ c.base w ∧ |U - W| ≤ c.base w * (dist x y + 2 / R) := by
  intro U W
  have ha : |U| ≤ c.A * (c.scale.K * w ^ (-c.γ)) := c.center h hp hr hx i σ
  have hb : |U - W| ≤
      c.C * (64 / w) * (c.scale.K * w ^ (-c.γ)) * (dist x y + 2 / R) :=
    c.change h hp hr hx hxy i σ
  have h₁ := c.arm_pos
  have h₂ := c.lip_pos
  have h₃ := c.scale.pos
  have h₄ := h.pos
  have h₅ := h.positive
  have hn : 0 ≤ c.C * (64 / w) * (c.scale.K * w ^ (-c.γ)) := by positivity
  rw [base, add_mul]
  refine ⟨ha.trans (le_add_of_nonneg_right hn), ?_,
    hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))⟩
  have hc := hb.trans (mul_le_of_le_one_right hn (h.short hxy))
  have hd := abs_sub U (U - W)
  rw [sub_sub_cancel] at hd
  exact hd.trans (add_le_add ha hc)

theorem bounded (h : Resolution R w t) (hp : LocalLaw D R V p) (hr : w ≤ r)
    (hx : x ∈ interior V n r) :
    |weightedMoment p 1 (field ν D R) x| ≤ c.base w ^ n := by
  have hxx : dist x x ≤ w / 256 := by rw [dist_self]; exact div_nonneg h.pos.le (by norm_num)
  rw [h.product hp hr hx hxx ν]
  apply hp.abs_mean
  intro σ
  simpa only [Finset.card_univ, Fintype.card_fin] using
    abs_prod_le _ (fun i => (c.one_label h hp hr hx hxx i σ).1) Finset.univ

theorem change_near (h : Resolution R w t) (hp : LocalLaw D R V p) (hr : w ≤ r)
    (hx : x ∈ interior V n r) (hxy : dist x y ≤ w / 256) :
    |weightedMoment p 1 (field ν D R) x - weightedMoment p 1 (field ν D R) y| ≤
      n * c.base w ^ n * (dist x y + 2 / R) := by
  have hxx : dist x x ≤ w / 256 := by rw [dist_self]; exact div_nonneg h.pos.le (by norm_num)
  rw [h.product hp hr hx hxx ν, h.product hp hr hx hxy ν, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  apply hp.abs_mean
  intro σ
  have hR := h.positive
  have hc (i) := c.one_label h hp hr hx hxy i σ
  simpa only [Finset.card_univ, Fintype.card_fin] using
    abs_prod_sub_le _ _ (fun i => (hc i).1) (fun i => (hc i).2.1)
      (fun i => (hc i).2.2) (c.base_pos h.pos).le (by positivity) Finset.univ

end InteriorEstimate
end UniqueCFT.Lattice.Collision
end
