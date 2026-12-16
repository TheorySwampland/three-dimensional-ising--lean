module

public import UniqueCFT.Conformal.Modular.Table.Tile.Packing
public import UniqueCFT.Conformal.Modular.Table.Tile.Margin
public import UniqueCFT.Entropy.Pulse.Spread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite collection of equal, disjoint, local changes of the upper
profile. Taking their sum preserves both height and Lipschitz constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Wedge Geometry.RayCut Geometry.Pulse Entropy.Pulse Entropy.Pressure Set Filter
open scoped Topology

variable {R h τ k B : ℝ} {m M : ℕ} {f : Profile}

/-- A bounded rise supported within the chosen physical radius. -/
structure Change (R B : ℝ) (f : Profile) : Prop where
  radius : 0 ≤ B
  direction : Direction f
  slope : Slope f 1
  small : ∀ x, f x ≤ R/8
  support : ∀ x, f x ≠ 0 → |x| ≤ B

theorem plateau_change {c : ℝ} (hc : 0 ≤ c) (hb : c ≤ R/8) (n : ℕ) :
    Change R (c+n) (plateau c n) where
  radius := by positivity
  direction := ⟨fun x => (plateau.bounds hc n x).1, plateau.continuous _ _,
    c, fun x => (plateau.bounds hc n x).2⟩
  slope := plateau.slope c n
  small x := (plateau.bounds hc n x).2.trans hb
  support x hx := (lt_of_not_ge fun he => hx (plateau.compact hc n x he)).le

def copy (R h τ k : ℝ) (f : Profile) (i : ℕ) := offsetProfile (mark R h τ k i) f

def packet (R h τ k : ℝ) (f : Profile) (t : Finset ℕ) :=
  ∑ i ∈ t, copy R h τ k f i

variable (s : Speed R h τ k) (d : Change R B f) {t : Finset ℕ}

include d in
theorem copy_direction (h τ k : ℝ) (i : ℕ) : Direction (copy R h τ k f i) := by
  obtain ⟨A,ha⟩ := d.direction.bounded
  exact ⟨fun x => d.direction.nonneg (x - mark R h τ k i), d.direction.continuous.comp
    (continuous_id.sub continuous_const), A, fun x => ha (x - mark R h τ k i)⟩

include d in
theorem packet_direction (h τ k : ℝ) (t : Finset ℕ) : Direction (packet R h τ k f t) :=
  Direction.sum fun i _ => copy_direction d h τ k i

def Spaced (R h τ k B : ℝ) (t : Finset ℕ) : Prop :=
  ∀ i ∈ t, ∀ j ∈ t, i ≠ j → 2*B+1 < |mark R h τ k j - mark R h τ k i|

variable (e : Spaced R h τ k B t)
include d e

theorem packet_value {x : ℝ} (hx : packet R h τ k f t x ≠ 0) :
    ∃ i ∈ t, packet R h τ k f t x = copy R h τ k f i x ∧
      |x - mark R h τ k i| ≤ B := by
  unfold packet at *
  rw [Finset.sum_apply] at hx
  obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hu : |x - mark R h τ k i| ≤ B := d.support _ hn
  refine ⟨i,hi,?_,hu⟩
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i hi]
  intro j hj hne
  by_contra hz
  have hv : |x - mark R h τ k j| ≤ B := d.support _ hz
  have hq := abs_le.mp hu
  have hr := abs_le.mp hv
  have hh := e i hi j hj hne.symm
  exact not_le_of_gt hh (abs_le.mpr ⟨by linarith only [hq,hr], by linarith only [hq,hr]⟩)

theorem packet_small (x : ℝ) : packet R h τ k f t x ≤ R/8 := by
  by_cases hx : packet R h τ k f t x = 0
  · exact hx.trans_le ((d.direction.nonneg x).trans (d.small x))
  obtain ⟨_,_,he,_⟩ := packet_value d e hx
  rw [he]
  exact d.small _

private theorem packet_diff (x y : ℝ) :
    packet R h τ k f t y - packet R h τ k f t x ≤ |x-y| := by
  by_cases hy : packet R h τ k f t y = 0
  · rw [hy]
    exact (sub_nonpos.mpr ((packet_direction d h τ k t).nonneg x)).trans (abs_nonneg _)
  obtain ⟨i,hi,he,_⟩ := packet_value d e hy
  have hu : copy R h τ k f i x ≤ packet R h τ k f t x := by
    rw [packet, Finset.sum_apply]
    exact Finset.single_le_sum (fun j _ => (copy_direction d h τ k j).nonneg x) hi
  rw [he]
  refine (sub_le_sub_left hu _).trans ((le_abs_self _).trans ?_)
  have hs := d.slope (x - mark R h τ k i) (y - mark R h τ k i)
  rwa [one_mul, sub_sub_sub_cancel_right] at hs

theorem packet_slope : Slope (packet R h τ k f t) 1 := by
  intro x y
  rw [one_mul,abs_le]
  have hu := packet_diff d e y x
  rw [abs_sub_comm] at hu
  exact ⟨by linarith only [hu],packet_diff d e x y⟩

include s in
theorem packet_inside (hk : 0 < k) (ht : ∀ i ∈ t, Middle m i) (hl : 6*B ≤ m*h)
    (x : ℝ) (hx : packet R h τ k f t x ≠ 0) :
    m*h/6 ≤ x ∧ x ≤ mark R h τ k m - m*h/6 := by
  obtain ⟨i, hi, _, hu⟩ := packet_value d e hx
  have hv := mark_sub s hk (Nat.zero_le i)
  have hw := mark_sub s hk (ht i hi).le
  simp only [mark, Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_zero] at hv
  change i*h ≤ mark R h τ k i at hv
  obtain ⟨hm,hM⟩ := (ht i hi).bounds s.step
  constructor <;> linarith only [hl, hm,hM,hv,hw,(abs_le.mp hu).1,(abs_le.mp hu).2]

end UniqueCFT.Modular.Table.Tile
end
