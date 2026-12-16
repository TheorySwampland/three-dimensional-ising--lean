module

public import UniqueCFT.Lattice.SignedPivot.OrdinaryBox
public import UniqueCFT.Lattice.Fusion.Profile
import UniqueCFT.Lattice.Fusion.Leg.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalized ordinary factors, total mass, and one-visit lower
bound in a finite free box. A single box threshold works for all
possible pairs of sites under the two magnetic probes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Filter
open IsingI.BoxHit (density density_pos)

variable {ν : CriticalState} {n m D N L : ℕ} {C ε : ℝ}


theorem LegBounds.diagonal_average (l : LegBounds ν n m D N C ε) (i : Fin N) :
    avg₂ (evenShell (shellRadius n D i)) (evenShell (shellRadius n D i))
      (fun z w => spinCorrelation ν (w-z) / spinCorrelation ν w) ≤ C := by
  have hp : 0 < ((evenShell (shellRadius n D i)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (l.nonempty i))
  simp only [avg₂, avg, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (l.same i)
    (by positivity)) (by positivity)).trans_eq ?_
  field_simp

private theorem pay_start {x y t K δ : ℝ} (he : 0 < ε) (hk : 1 ≤ K) (hd : 4*ε ≤ δ)
    (hx : 1-2*ε ≤ x) (hy : 0 ≤ y ∧ y ≤ K) (ht : t-2*ε ≤ y) :
    t-(2*K^2+K)*δ ≤ x*y := by
  have h₁ := mul_le_mul_of_nonneg_right hx hy.1
  have h₂ := mul_le_mul_of_nonneg_left hy.2 (by positivity : 0 ≤ 2*ε)
  have h₃ : 2*ε+2*ε*K ≤ (2*K^2+K)*δ := by
    refine le_trans (b := K*(4*ε)) ?_ (mul_le_mul (le_add_of_nonneg_left (by positivity))
      hd (by positivity) (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hk he.le]
  linarith only [h₁,h₂,h₃,ht]

theorem LegBounds.ordinary_profile (l : LegBounds ν n m D N C ε) (hc : 1 ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1) {K δ : ℝ} (hk : 4*C ≤ K) (hd : 4*ε ≤ δ)
    (b : ReferenceBox ν n m D N L ε) {u v : Site} (huL : u ∈ box L) (hvL : v ∈ box L)
    (hu : latticeRadius u ≤ 3*n) (hv : m ≤ 2*latticeRadius v) (hv' : v ∈ box m) :
    Profile (fun i : Fin N => evenShell (shellRadius n D i))
      (fun z => freePair L u z / spinCorrelation ν z)
      (fun z => freePair L z v / density ν m)
      (fun z w => freePair L z w / spinCorrelation ν w) K δ ∧
    freePair L u v / density ν m ≤ 2*K^3 ∧
    ∀ i : Fin N, ∀ z ∈ evenShell (shellRadius n D i),
      freePair L u v / density ν m - (2*K^2+K)*δ ≤
        freePair L u z / spinCorrelation ν z * (freePair L z v / density ν m) := by
  have hp := density_pos ν l.outer_pos
  have hk' : 1 ≤ K := by linarith only [hc,hk]
  have hc' : C ≤ K := by linarith only [hc,hk]
  have hd' : ε ≤ δ := by linarith only [he,hd]
  have right (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) :
      0 ≤ freePair L z v / density ν m ∧ freePair L z v / density ν m ≤ K :=
    ⟨div_nonneg (freePair_nonneg _ _ _) hp.le,
      (div_le_div_of_nonneg_right (freePair_le ν (b.contains i z hz) hvL) hp.le).trans
        ((l.endBound i z hz v hv).trans hc')⟩
  have lower (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) :
      spinCorrelation ν (v-u) / density ν m - 2*ε ≤ freePair L z v / density ν m := by
    have h₁ := (abs_le.mp (l.finish i z hz u hu v hv)).1
    have h₂ := b.finish i z hz v hv'
    linarith only [h₁,h₂]
  have upper := div_le_div_of_nonneg_right (freePair_le ν huL hvL) hp.le
  refine ⟨⟨l.nonempty, ?_, right, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i z hz
    refine ⟨div_nonneg (freePair_nonneg _ _ _) (spin_pos ν z).le,
      (div_le_div_of_nonneg_right (freePair_le ν huL (b.contains i z hz))
        (spin_pos ν z).le).trans ?_⟩
    have h := (abs_le.mp (l.start i z hz u hu)).2
    linarith only [h,he',hc,hk]
  · exact fun _ _ z w _ _ => div_nonneg (freePair_nonneg _ z w) (spin_pos ν w).le
  · intro i
    refine le_trans ?_ ((l.diagonal_average i).trans hc')
    exact avg_mono fun z hz => avg_mono fun w hw =>
      div_le_div_of_nonneg_right (freePair_le ν (b.contains i z hz) (b.contains i w hw))
        (spin_pos ν w).le
  · intro i j hij z hz w hw
    exact (div_le_div_of_nonneg_right (freePair_le ν (b.contains i z hz) (b.contains j w hw))
      (spin_pos ν w).le).trans ((l.forward i j hij z hz w hw).trans (add_le_add le_rfl hd'))
  · intro i j hij z hz w hw
    exact (div_le_div_of_nonneg_right (freePair_le ν (b.contains j w hw) (b.contains i z hz))
      (spin_pos ν z).le).trans ((l.reverse i j hij z hz w hw).trans hd')
  · intro i j _ z hz w hw
    refine (div_le_div_of_nonneg_right (freePair_le ν (b.contains j w hw) hvL) hp.le).trans ?_
    have h := (abs_le.mp (l.finish j w hw u hu v hv)).2
    linarith only [h,lower i z hz,he,hd]
  · refine upper.trans ((l.pair u hu v hv).trans (hc'.trans ?_))
    have hh : K ≤ K^3 := by simpa using (pow_le_pow_right₀ hk' (show 1 ≤ 3 by decide))
    linarith only [hh,hk']
  intro i z hz
  refine pay_start he hk' hd (b.start i z hz u hu) (right i z hz) ?_
  exact (sub_le_sub upper le_rfl).trans (lower i z hz)

end UniqueCFT.Fusion
end
