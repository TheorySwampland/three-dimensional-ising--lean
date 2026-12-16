module

public import UniqueCFT.Conformal.Modular.Table.Tile.Apart
public import UniqueCFT.Conformal.Modular.Table.Tile.Batch
public import UniqueCFT.Entropy.Pulse.Guarded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Geometric conditions for a simultaneous change. For every sufficiently
long packing the changed pair is guarded, has the same lower edge and
admits both the terminal disk and the continuing arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Wedge Geometry.Pulse Entropy.Pulse Entropy.Pressure Set Filter
open scoped Topology

variable {R h τ k B : ℝ} {m M : ℕ} {t : Finset ℕ} {f : Profile} {s : Speed R h τ k}

structure Layout (s : Speed R h τ k) (f : Profile) (m : ℕ) (t : Finset ℕ) : Prop where
  positive : 0 < m
  middle : ∀ i ∈ t, Middle m i
  direction : Direction f
  slope : Slope (packet R h τ k f t) 1
  small : ∀ x, packet R h τ k f t x ≤ R/8
  inside : ∀ x, packet R h τ k f t x ≠ 0 →
    m*h/6 ≤ x ∧ x ≤ mark R h τ k m - m*h/6
  terminal : R/8 ≤ slack R k * (m*h/6)^2

theorem packing_layout (s : Speed R h τ k) (hk : 0 < k) (d : Change R B f) :
    ∀ᶠ M : ℕ in atTop,
      Layout s f (count (spacing B h) M) (indices (spacing B h) M) := by
  have ht := count_tendsto s.step (spacing_pos B h)
  let L := Real.sqrt ((R/8) / slack R k)
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (eventually_ge_atTop (6*B)),
    ht.eventually (eventually_ge_atTop (6*L))] with M hm h₁ h₂
  have he : Spaced R h τ k B (indices (spacing B h) M) :=
    fun _ hi _ hj hn => indices_separate s hk hi hj hn
  have hj : ∀ i ∈ indices (spacing B h) M, Middle (count (spacing B h) M) i :=
    fun _ hi => index_middle hi
  have hc : 0 < count (spacing B h) M :=
    Nat.mul_pos (Nat.mul_pos (by decide) hm) (spacing_pos _ _)
  refine ⟨hc,hj,d.direction,packet_slope d he,packet_small d he,
    packet_inside s d he hk hj h₁,?_⟩
  rw [← div_le_iff₀' (slack_pos s)]
  have hl : L ≤ count (spacing B h) M * h / 6 := by linarith only [h₂]
  have h₀ : 0 ≤ R/8 / slack R k :=
    div_nonneg (div_nonneg s.radius.le (by norm_num)) (slack_pos s).le
  exact (Real.sq_sqrt h₀).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2)

namespace Layout

variable (l : Layout s f m t)
include l

theorem change : Direction (packet R h τ k f t) := by
  refine Direction.sum fun i _ => ?_
  obtain ⟨A,ha⟩ := l.direction.bounded
  exact ⟨fun x => l.direction.nonneg (x-mark R h τ k i),
    l.direction.continuous.comp (continuous_id.sub continuous_const),
    A,fun x => ha (x-mark R h τ k i)⟩

omit l in
include s in
theorem mark_le : mark R h τ k m ≤ duration h (long m) := by
  have he := s.position_after (long_straight m) (abs_of_pos s.radius).le
    (sub_le_self (duration h (long m)) (mul_pos s.shoulder s.step).le)
  have ha : (m:ℝ)*h ≤ duration h (long m) := by
    rw [long_duration]
    linarith only [mul_nonneg (Nat.cast_nonneg m) s.step.le]
  exact (mark_eq s le_rfl).symm.le.trans (((s.top (long m)).monotone ha).trans_eq he)

theorem zero (x : ℝ) (hx : x ≤ m*h/12 ∨ duration h (long m) - m*h/12 ≤ x) :
    packet R h τ k f t x = 0 := by
  by_contra h
  obtain ⟨h₁,h₂⟩ := l.inside x h
  have hp := mul_pos (Nat.cast_pos.mpr l.positive : (0:ℝ) < m) s.step
  rcases hx with hx | hx <;> linarith only [hx,h₁,h₂,mark_le (s := s) (m := m),hp]

def rails (l : Layout s f m t) : Rails (2*R) (duration h (long m)) where
  g := background s m + packet R h τ k f t
  k := s.lowerProfile (long m)
  pos := mul_pos two_pos s.radius
  length := duration_nonneg s.step.le _
  g_cont := (s.continuous_upperProfile _).add l.change.continuous
  k_cont := s.continuous_lowerProfile _
  g_out x hx := by
    have h₀ := mul_nonneg (Nat.cast_nonneg m) s.step.le
    have hz := l.zero x (by
      rcases not_and_or.mp hx with h | h
      · left; linarith only [h₀,h]
      · right; linarith only [h₀,h])
    rw [Pi.add_apply, hz, add_zero]
    exact (s.profiles_support (long_straight m) hx).1
  k_out _ hx := (s.profiles_support (long_straight m) hx).2
  gap := by
    refine ⟨R, s.radius, fun x y => ?_⟩
    rw [Pi.add_apply, background]
    linarith only [s.profile_gap (long m) x y,l.small x,s.radius]

theorem guarded : l.rails.Guarded := by
  obtain ⟨C,hC⟩ := (s.guarded (long_straight m)).upper
  obtain ⟨e,he,hE⟩ := (s.guarded (long_straight m)).near
  have hu := div_pos (mul_pos (Nat.cast_pos.mpr l.positive : (0:ℝ) < m) s.step)
    (by norm_num : (0:ℝ) < 12)
  refine ⟨⟨C+1, fun x y => ?_⟩,(s.guarded (long_straight m)).lower,
    min e (m*h/12),lt_min he hu,fun x hx => ?_⟩
  · change |(background s m + packet R h τ k f t) x -
        (background s m + packet R h τ k f t) y| ≤ _
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    have hs := l.slope x y
    rw [abs_sub_comm] at hs
    exact (abs_add_le _ _).trans (add_le_add (hC x y) hs)
  · have ht := hE x (hx.imp (fun h => h.trans (min_le_left _ _))
      (fun he' => by linarith only [he',min_le_left e (m*h/12)]))
    have hz := l.zero x (hx.imp (fun h => h.trans (min_le_right _ _))
      (fun he' => by linarith only [he',min_le_right e (m*h/12)]))
    exact ⟨(congrArg (background s m x + ·) hz).trans ((add_zero _).trans ht.1),ht.2⟩

def pair (l : Layout s f m t) : Rails.GuardedPair (2*R) (duration h (long m)) :=
  ⟨l.rails,l.guarded⟩

theorem grows : s.guardedPair (long_straight m) ≤ l.pair :=
  ⟨le_add_of_nonneg_right l.change.nonneg, le_rfl⟩

theorem disk : finish R h τ k (first m) ⊆ region l.rails.g :=
  finish_subset s l.small (fun x hx => (l.inside x hx).2) l.terminal

theorem arm : onward R h τ k (first m) (tail m) ⊆ region l.rails.g :=
  onward_subset s l.small (fun x hx => (l.inside x hx).2) l.terminal

end Layout
end UniqueCFT.Modular.Table.Tile
end
