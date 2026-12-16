module

public import UniqueCFT.Geometry.Sector.Level.Basic
public import UniqueCFT.Geometry.Sector.Outside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small cost of a single thin opening

Pack a fixed number of separated translates inside an interval where
all readings change little. Their total cost is bounded by the two
constant profiles, independently of the number of copies.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Wedge Set

structure OutwardCost (H : Profile → ℝ) (c d : ℝ) : Prop where
  mono : ∀ {F G : Profile}, Band c d F → Band c d G → F ≤ G → H G ≤ H F
  add : ∀ {z : ℝ} {F G : Profile}, Outward c d z F G →
    H (F ⊓ G) + H (const d) = H F + H G
  shift : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ t : ℝ, |t| < δ → ∀ F : Profile, Band c d F →
      |H (fun y => F (y-t)) - H F| < η

namespace OutwardCost

variable {H : Profile → ℝ} {c d z t η : ℝ} {F : Profile}

theorem pack (h : OutwardCost H c d) (hcd : c ≤ d) (hc : Continuous F)
    (hb : ∀ y, F y ∈ Icc c d) (ht : 0 < t)
    (hs : ∀ y, t/4 ≤ |y-z| → F y = d)
    (N : ℕ) (hu : ∀ n : ℕ, n < N → |H (fun y => F (y-n*t)) - H F| < η) :
    ∃ G : Profile, Continuous G ∧ (∀ y, G y ∈ Icc c d) ∧
      (∀ y, z+N*t-t/2 ≤ y → G y = d) ∧
      N * (H F - H (const d) - η) ≤ H G - H (const d) := by
  induction N with
  | zero =>
    exact ⟨const d,continuous_const,fun _ => ⟨hcd,le_rfl⟩,fun _ _ => rfl,by simp⟩
  | succ n ih =>
    obtain ⟨G,hG,hbG,hG',he⟩ := ih (fun i hi => hu i (Nat.lt_succ_of_lt hi))
    let J : Profile := fun y => F (y-n*t)
    have ho : Outward c d (z+n*t-3*t/8) G J := by
      refine ⟨hG,hc.comp (continuous_id.sub continuous_const),hbG,
        fun _ => hb _,t/8,by positivity,?_,?_⟩
      · exact fun y hy => hG' y (by linarith only [hy])
      · intro y hy
        exact hs _ (le_trans (by linarith only [hy]) (neg_le_abs _))
    refine ⟨G ⊓ J, hG.min ho.right, ho.both_bound, ?_, ?_⟩
    · intro y hy
      rw [Nat.cast_succ] at hy
      have hj : J y = d := hs _ (le_trans (by linarith only [hy,ht]) (le_abs_self _))
      rw [Pi.inf_apply, hG' y (by linarith only [hy,ht]), hj, inf_idem]
    · have hj : -η < H J - H F := (abs_lt.mp (hu n (Nat.lt_succ_self n))).1
      rw [Nat.cast_succ]
      linarith only [he,hj,h.add ho]

theorem single (h : OutwardCost H c d) (hcd : c ≤ d) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ (z : ℝ) (F : Profile), Continuous F →
      (∀ y, F y ∈ Icc c d) → (∀ y, r ≤ |y-z| → F y = d) →
      H F - H (const d) < η := by
  obtain ⟨δ,hδ,hu⟩ := h.shift _ (half_pos hη)
  obtain ⟨N,hN⟩ := exists_nat_gt ((H (const c) - H (const d))/(η/2))
  rw [div_lt_iff₀ (half_pos hη)] at hN
  let t := δ / (N+1)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t/4,by positivity,?_⟩
  intro z F hc hb hs
  have hv (n : ℕ) (hn : n < N) :
      |H (fun y => F (y-n*t)) - H F| < η/2 := by
    refine hu _ ?_ _ ⟨hc.upperSemicontinuous,hb⟩
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*t), show (n:ℝ)*t = n*δ/(N+1) by
      rw [mul_div_assoc],div_lt_iff₀ (by positivity : (0:ℝ)<N+1),mul_comm δ]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_of_lt hn) hδ
  obtain ⟨G,hG,hbG,_,he⟩ := h.pack hcd hc hb ht hs N hv
  have hlim : H G ≤ H (const c) :=
    h.mono ⟨continuous_const.upperSemicontinuous,fun _ => ⟨le_rfl,hcd⟩⟩
      ⟨hG.upperSemicontinuous,hbG⟩ (fun y => (hbG y).1)
  by_contra! hx
  have hi := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  linarith only [hN,he,hlim,hi]

end OutwardCost
end UniqueCFT.Geometry.Sector.Level
end
