module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Bounds in a diameter and a separation scale. The power paid
in the diameter is fixed before the power of separation is given. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

structure Scale (ι : Type*) where
  extent : ι → ℝ
  gap : ι → ℝ
  wide : ∀ i, 1 ≤ extent i
  apart : ∀ i, 1 ≤ gap i

namespace Scale

variable {ι κ τ : Type*} {s : Scale ι} {f g h : ι → ℝ}

def coarse (s : Scale ι) : Scale ι := ⟨s.extent,fun _ => 1,s.wide,fun _ => le_rfl⟩

def pull (s : Scale ι) (u : κ → ι) : Scale κ :=
  ⟨s.extent ∘ u,s.gap ∘ u,fun k => s.wide (u k),fun k => s.apart (u k)⟩

def Bound (s : Scale ι) (f : ι → ℝ) : Prop :=
  ∃ Q : ℕ, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ i, s.gap i ^ N * |f i| ≤ C * s.extent i ^ Q

theorem extent_pos (s : Scale ι) (i : ι) : 0 < s.extent i := zero_lt_one.trans_le (s.wide i)
theorem gap_pos (s : Scale ι) (i : ι) : 0 < s.gap i := zero_lt_one.trans_le (s.apart i)

theorem coarse_iff : s.coarse.Bound f ↔
    ∃ Q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |f i| ≤ C * s.extent i ^ Q := by
  constructor
  · rintro ⟨Q,hQ⟩
    obtain ⟨C,hC,hc⟩ := hQ 0
    exact ⟨Q,C,hC,by simpa only [coarse,pow_zero,one_mul] using hc⟩
  rintro ⟨Q,C,hC,hc⟩
  exact ⟨Q,fun N => ⟨C,hC,by simpa only [coarse,one_pow,one_mul] using hc⟩⟩

theorem Bound.slow (hf : s.Bound f) : s.coarse.Bound f := by
  obtain ⟨Q,hQ⟩ := hf
  obtain ⟨C,hC,hc⟩ := hQ 0
  exact coarse_iff.mpr ⟨Q,C,hC,by simpa only [pow_zero,one_mul] using hc⟩

theorem constant (s : Scale ι) (c : ℝ) : s.coarse.Bound (fun _ => c) :=
  coarse_iff.mpr ⟨0,|c|,abs_nonneg _,fun _ => by rw [pow_zero,mul_one]⟩

theorem power (s : Scale ι) (n : ℕ) : s.coarse.Bound (fun i => s.extent i ^ n) :=
  coarse_iff.mpr ⟨n,1,zero_le_one,fun i => by
    rw [abs_of_nonneg (pow_nonneg (s.extent_pos i).le n),one_mul]⟩

theorem zero (s : Scale ι) : s.Bound (fun _ => 0) :=
  ⟨0,fun _ => ⟨0,le_rfl,fun _ => by simp⟩⟩

theorem Bound.pull (hf : s.Bound f) (u : κ → ι) : (s.pull u).Bound (fun k => f (u k)) := by
  obtain ⟨Q,hQ⟩ := hf
  refine ⟨Q,fun N => ?_⟩
  obtain ⟨C,hC,hc⟩ := hQ N
  exact ⟨C,hC,fun k => hc (u k)⟩

theorem Bound.mono (hf : s.Bound f) (h : ∀ i, |g i| ≤ |f i|) : s.Bound g := by
  obtain ⟨Q,hQ⟩ := hf
  refine ⟨Q,fun N => ?_⟩
  obtain ⟨C,hC,hc⟩ := hQ N
  exact ⟨C,hC,fun i => (mul_le_mul_of_nonneg_left (h i)
    (pow_nonneg (s.gap_pos i).le N)).trans (hc i)⟩

theorem Bound.le (hf : s.Bound f) (h : ∀ i, |g i| ≤ f i) : s.Bound g :=
  hf.mono fun i => (h i).trans (le_abs_self _)

theorem Bound.congr (hf : s.Bound f) (h : ∀ i, f i = g i) : s.Bound g :=
  (funext h : f = g) ▸ hf

theorem Bound.combine (hf : s.Bound f) (hg : s.Bound g)
    (hh : ∀ i, |h i| ≤ |f i|+|g i|) : s.Bound h := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  refine ⟨max P Q,fun N => ?_⟩
  obtain ⟨C,hC,hc⟩ := hP N
  obtain ⟨D,hD,hd⟩ := hQ N
  refine ⟨C+D,add_nonneg hC hD,fun i => ?_⟩
  refine (mul_le_mul_of_nonneg_left (hh i) (pow_nonneg (s.gap_pos i).le N)).trans ?_
  rw [mul_add,add_mul]
  exact add_le_add
    ((hc i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (s.wide i) (le_max_left _ _)) hC))
    ((hd i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (s.wide i) (le_max_right _ _)) hD))

theorem Bound.add (hf : s.Bound f) (hg : s.Bound g) : s.Bound (fun i => f i+g i) :=
  hf.combine hg fun _ => abs_add_le _ _

theorem Bound.sub (hf : s.Bound f) (hg : s.Bound g) : s.Bound (fun i => f i-g i) :=
  hf.combine hg fun _ => abs_sub _ _

theorem Bound.mul (hf : s.Bound f) (hg : s.coarse.Bound g) :
    s.Bound (fun i => f i*g i) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,D,hD,hd⟩ := coarse_iff.mp hg
  refine ⟨P+Q,fun N => ?_⟩
  obtain ⟨C,hC,hc⟩ := hP N
  refine ⟨C*D,mul_nonneg hC hD,fun i => ?_⟩
  rw [abs_mul,← mul_assoc,pow_add,mul_mul_mul_comm C]
  exact mul_le_mul (hc i) (hd i) (abs_nonneg _)
    (mul_nonneg hC (pow_nonneg (s.extent_pos i).le P))

theorem Bound.left (hf : s.Bound f) (hg : s.coarse.Bound g) :
    s.Bound (fun i => g i*f i) := (hf.mul hg).congr (fun i => mul_comm (f i) _)

theorem Bound.mul_const (hf : s.Bound f) (c : ℝ) :
    s.Bound (fun i => f i*c) := hf.mul (s.constant c)

theorem Bound.const_mul (hf : s.Bound f) (c : ℝ) :
    s.Bound (fun i => c*f i) := hf.left (s.constant c)

theorem sum {F : τ → ι → ℝ} (t : Finset τ) (hF : ∀ k, s.Bound (F k)) :
    s.Bound (fun i => ∑ k ∈ t, F k i) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using s.zero
  | @insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hF k).add ih

theorem Bound.abs (hf : s.Bound f) : s.Bound (fun i => |f i|) :=
  hf.mono fun _ => (abs_abs _).le

theorem Bound.of_square (hf : s.Bound (fun i => f i ^ 2)) : s.Bound f := by
  obtain ⟨Q,hQ⟩ := hf
  refine ⟨Q,fun N => ?_⟩
  obtain ⟨C,hC,hc⟩ := hQ (2*N)
  refine ⟨C+1,by positivity,fun i => ?_⟩
  have hh : (s.gap i ^ N * |f i|)^2 ≤ C * s.extent i ^ Q := by
    rw [mul_pow,sq_abs,←pow_mul,Nat.mul_comm]
    simpa only [abs_of_nonneg (sq_nonneg (f i))] using hc i
  have h₁ := one_le_pow₀ (s.wide i) (n := Q)
  rw [add_mul,one_mul]
  linarith only [hh,h₁,mul_nonneg (pow_nonneg (s.gap_pos i).le N) (abs_nonneg (f i)),
    sq_nonneg (s.gap i ^ N * |f i| - 1)]

end Scale
end UniqueCFT.Report.Arc.Separation
end
