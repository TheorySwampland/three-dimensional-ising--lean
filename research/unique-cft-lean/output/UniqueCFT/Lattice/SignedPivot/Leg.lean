module

public import UniqueCFT.Lattice.SignedPivot.Middle
import UniqueCFT.Lattice.Fusion.Leg.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Both end legs of the two-ghost graph are approximated by their
one-ghost counterparts with the same bound at every site of every
intermediate shell. The order of endpoints matches the visit formula. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D (NormalizationTest RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit hiding RealTest
open IsingI.BoxHit (density density_pos)

variable {ν : CriticalState} {n m D N L : ℕ} {C ε : ℝ} {f g : RealTest}


private theorem corr_flip {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : RandomCurrent.Graph V E) (x y : V) :
    G.corr Finset.univ x y = G.corr Finset.univ y x := by
  simp only [RandomCurrent.Graph.corr, RandomCurrent.pair, add_comm]

private theorem left_error {a z b x q K : ℝ} (ha : 0 < a) (hz : 0 < z) (hb : 0 < b)
    (hq : 0 ≤ q) (hc : 0 ≤ K) (hx : a*x/z ≤ K) (hq' : a*q/b ≤ K)
    (he : b/a ≤ ε) : a*(x*q)/z ≤ K^2 * ε := by
  have hh : a*x/z * (a*q/b) ≤ K^2 := by
    rw [sq]
    exact mul_le_mul hx hq' (by positivity) hc
  calc
    a*(x*q)/z = a*x/z * (a*q/b) * (b/a) := by field_simp
    _ ≤ K^2 * ε := mul_le_mul hh he (by positivity) (sq_nonneg K)

theorem LegBounds.left (l : LegBounds ν n m D N C ε) (p : NormalizationTest)
    (hf : Mixing.WindowTest 2 3 f) (hg : Mixing.WindowTest (1/2) 1 g)
    (hc : 1 ≤ C) (he : ε ≤ 1) {L : ℕ}
    (hs : ∑ x, boxDose ν p n f L x ≤ C / Real.sqrt (density ν n))
    (ht : ∑ y, boxDose ν p m g L y ≤ C / Real.sqrt (density ν m))
    (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) (hzL : z ∈ box L) :
    let A₀ := Real.sqrt (density ν n) * (ghost (Grid.graph (box L)) (boxDose ν p n f L) 0
      (boxDose_nonneg ν p hf n L) le_rfl).corr Finset.univ
        (.inr false) (.inl (atSite L z)) / spinCorrelation ν z
    let A := Real.sqrt (density ν n) * (ghost (Grid.graph (box L))
      (boxDose ν p n f L) (boxDose ν p m g L) (boxDose_nonneg ν p hf n L)
      (boxDose_nonneg ν p hg m L)).corr Finset.univ
        (.inr false) (.inl (atSite L z)) / spinCorrelation ν z
    0 ≤ A₀ ∧ A₀ ≤ A ∧ A ≤ 10*C^3 ∧ A ≤ A₀ + (10*C^3)^2 * ε := by
  have hz' := spin_pos ν z
  have ha := density_pos ν l.inner_pos
  have hb := density_pos ν l.outer_pos
  have ha' := Real.sqrt_pos.mpr ha
  have hb' := Real.sqrt_pos.mpr hb
  have hc' := zero_lt_one.trans_le hc
  have hs' := boxDose_nonneg ν p hf n L
  have ht' := boxDose_nonneg ν p hg m L
  let G := Grid.graph (box L)
  let x := atSite L z
  have hq := (ghost G _ _ hs' ht').corr_nonneg Finset.univ (.inr false) (.inr true)
  have hm := ghost_inner_mono G _ _ hs' ht' x
  have hu := ghost_leg G _ _ hs' ht' x false
  have hd := ghost_inner_le G _ _ hs' ht' x
  have hp := l.potential p hf hg hc he hs ht i z hz hzL
  have hr := l.ghost_mass p hf hg hc he hs ht
  have he' : 0 ≤ ε := (div_nonneg (mul_nonneg ha'.le hb'.le) hz'.le).trans (l.far i z hz)
  have hsmall := Real.sqrt_le_sqrt l.shrink
  rw [Real.sqrt_div hb.le, Real.sqrt_sq he'] at hsmall
  rw [corr_flip (ghost G _ 0 hs' le_rfl) (.inl x) (.inr false)] at hm hd
  rw [corr_flip (ghost G _ _ hs' ht') (.inl x) (.inr false)] at hm hu hd
  refine ⟨div_nonneg (mul_nonneg ha'.le ((ghost G _ 0 hs' le_rfl).corr_nonneg _ _ _)) hz'.le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm ha'.le) hz'.le,
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu ha'.le) hz'.le).trans hp, ?_⟩
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd ha'.le) hz'.le).trans ?_
  rw [mul_add, add_div]
  exact add_le_add le_rfl (left_error ha' hz' hb' hq (by positivity) hp hr hsmall)

theorem LegBounds.right (l : LegBounds ν n m D N C ε) (p : NormalizationTest)
    (hf : Mixing.WindowTest 2 3 f) (hg : Mixing.WindowTest (1/2) 1 g)
    (hc : 1 ≤ C) (he : ε ≤ 1) {L : ℕ}
    (hs : ∑ x, boxDose ν p n f L x ≤ C / Real.sqrt (density ν n))
    (ht : ∑ y, boxDose ν p m g L y ≤ C / Real.sqrt (density ν m))
    (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) (hzL : z ∈ box L) :
    let B₀ := (ghost (Grid.graph (box L)) 0 (boxDose ν p m g L) le_rfl
      (boxDose_nonneg ν p hg m L)).corr Finset.univ
        (.inl (atSite L z)) (.inr true) / Real.sqrt (density ν m)
    let B := (ghost (Grid.graph (box L))
      (boxDose ν p n f L) (boxDose ν p m g L) (boxDose_nonneg ν p hf n L)
      (boxDose_nonneg ν p hg m L)).corr Finset.univ
        (.inl (atSite L z)) (.inr true) / Real.sqrt (density ν m)
    0 ≤ B₀ ∧ B₀ ≤ B ∧ B₀ ≤ 10*C^3 ∧ B ≤ B₀ + (10*C^3)^2 * ε := by
  have hz' := spin_pos ν z
  have ha := density_pos ν l.inner_pos
  have hb := Real.sqrt_pos.mpr (density_pos ν l.outer_pos)
  have hc' := zero_lt_one.trans_le hc
  have hs' := boxDose_nonneg ν p hf n L
  have ht' := boxDose_nonneg ν p hg m L
  let G := Grid.graph (box L)
  let x := atSite L z
  have hq := (ghost G _ _ hs' ht').corr_nonneg Finset.univ (.inr false) (.inr true)
  have hm := ghost_outer_mono G _ _ hs' ht' x
  have hu := ghost_leg G 0 _ le_rfl ht' x true
  have hd := ghost_outer_le G _ _ hs' ht' x
  have hp := l.potential p hf hg hc he hs ht i z hz hzL
  have hr := l.ghost_mass p hf hg hc he hs ht
  refine ⟨div_nonneg ((ghost G 0 _ le_rfl ht').corr_nonneg _ _ _) hb.le,
    div_le_div_of_nonneg_right hm hb.le,
    (div_le_div_of_nonneg_right hu hb.le).trans (l.outer_potential p hf hg hc he hs ht i z hz hzL),
    (div_le_div_of_nonneg_right hd hb.le).trans ?_⟩
  rw [add_div]
  refine add_le_add le_rfl (paid_product (Real.sqrt_pos.mpr ha) hz' hb hq
    (by positivity) hp hr ?_)
  rw [Real.sq_sqrt ha.le]
  exact l.inner i z hz

end UniqueCFT.Fusion
end
