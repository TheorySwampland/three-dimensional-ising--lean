module

public import UniqueCFT.Analysis.Rigidity.Velocity.Perspective
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Minimization over a compact convex family of affine maps.
The denominator couples slope and displacement in the projection.
The first order inequality follows by an elementary comparison
along the segment to any competing affine map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Perspective

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b k K t : ℝ} {x u r d : E}

structure Bundle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k K : ℝ) where
  carrier : Set (ℝ × E)
  nonempty : carrier.Nonempty
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  bounds : ∀ p ∈ carrier, p.1 ∈ Icc k K

def value (p : ℝ × E) (x : E) : E := p.1 • x + p.2

def price (t : ℝ) (x u : E) (p : ℝ × E) := ‖u-value p x‖^2/(p.1-t)

theorem value_mix (p q : ℝ × E) (x : E) (s : ℝ) :
    value ((1-s) • p + s • q) x = value p x + s • (value q x - value p x) := by
  simp only [value,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  module

private theorem segment (ha : 0 < a) (hb : 0 < b)
    (h : ∀ s ∈ Ioc (0:ℝ) 1, ‖r‖^2/a ≤ ‖r-s • d‖^2/(a+s*(b-a))) :
    2*a*⟪r,d⟫+(b-a)*‖r‖^2 ≤ 0 := by
  by_contra! hn
  let R := 2*a*⟪r,d⟫+(b-a)*‖r‖^2
  let s := min 1 (R/(a*‖d‖^2+1))
  have hp : 0 < a*‖d‖^2+1 := by positivity
  have hs : 0 < s := lt_min zero_lt_one (div_pos hn hp)
  have hs' : s ≤ 1 := min_le_left _ _
  have hx : s*(a*‖d‖^2+1) ≤ R := (le_div_iff₀ hp).mp (min_le_right _ _)
  have hy : 0 < a+s*(b-a) := by
    rw [show a+s*(b-a) = (1-s)*a+s*b by ring]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs') ha.le) (mul_pos hs hb)
  have hz := (div_le_div_iff₀ ha hy).mp (h s ⟨hs,hs'⟩)
  rw [norm_sub_sq_real,norm_smul_of_nonneg hs.le,real_inner_smul_right] at hz
  have ht : R ≤ s*(a*‖d‖^2) := by
    apply (mul_le_mul_iff_right₀ hs).mp
    unfold R
    linarith only [hz]
  linarith only [hx,ht,hs]

namespace Bundle

variable (B : Bundle E k K) (ht : t < k)

include ht in
theorem minimum (x u : E) :
    ∃ p ∈ B.carrier, IsMinOn (price t x u) B.carrier p := by
  have hv : Continuous (value · x : (ℝ × E) → E) :=
    (continuous_fst.smul continuous_const).add continuous_snd
  exact B.compact.exists_isMinOn B.nonempty (((continuous_const.sub hv).norm.pow 2).continuousOn.div
    (continuous_fst.sub continuous_const).continuousOn
    (fun p hp => (sub_pos.mpr (ht.trans_le (B.bounds p hp).1)).ne'))

def best (x u : E) := (B.minimum ht x u).choose

def project (x u : E) := value (B.best ht x u) x

theorem mem (x u : E) : B.best ht x u ∈ B.carrier :=
  (B.minimum ht x u).choose_spec.1

theorem optimal (x u : E) {q : ℝ × E} (hq : q ∈ B.carrier) :
    price t x u (B.best ht x u) ≤ price t x u q :=
  (B.minimum ht x u).choose_spec.2 hq

theorem normal (x u : E) {q : ℝ × E} (hq : q ∈ B.carrier) :
    let p := B.best ht x u
    let r := u-B.project ht x u
    2*(p.1-t)*⟪r,value q x-B.project ht x u⟫+(q.1-p.1)*‖r‖^2 ≤ 0 := by
  let p := B.best ht x u
  have hp : p ∈ B.carrier := B.mem ht _ _
  have ha := sub_pos.mpr (ht.trans_le (B.bounds p hp).1)
  have hb := sub_pos.mpr (ht.trans_le (B.bounds q hq).1)
  change 2*(p.1-t)*⟪u-B.project ht x u,value q x-B.project ht x u⟫+
    (q.1-p.1)*‖u-B.project ht x u‖^2 ≤ 0
  rw [show q.1-p.1 = q.1-t-(p.1-t) by ring]
  apply segment ha hb
  intro s hs
  have hc := B.convex hp hq (sub_nonneg.mpr hs.2) hs.1.le (sub_add_cancel 1 s)
  have hm := B.optimal ht x u hc
  rw [price,price,value_mix,← sub_sub] at hm
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul] at hm
  rw [show (1-s)*p.1+s*q.1-t = p.1-t+s*(q.1-t-(p.1-t)) by ring] at hm
  exact hm

end Bundle
end UniqueCFT.Rigidity.Velocity.Perspective
end
