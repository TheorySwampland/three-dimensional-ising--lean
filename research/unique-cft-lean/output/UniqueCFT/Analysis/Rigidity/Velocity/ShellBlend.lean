module

public import UniqueCFT.Analysis.Rigidity.Velocity.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Linear interpolation between adjacent shells. Common weight pays
the local monotonicity bound. Only the unmatched weight pays a
pointwise velocity error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {ε η s t : ℝ} {x y u v w z : E}

def mix (t : ℝ) (u v : E) : E := (1-t) • u + t • v

theorem Near.mix (hu : Near F ε x u) (hv : Near F ε x v) (hs : s ∈ Icc (0:ℝ) 1) :
    Near F ε x (Velocity.mix s u v) := by
  have hk := sub_nonneg.mpr hs.2
  refine ⟨?_,?_⟩
  · rw [show Velocity.mix s u v - x = (1-s) • (u-x) + s • (v-x) by
      unfold Velocity.mix
      module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg hk,norm_smul_of_nonneg hs.1]
    linarith only [mul_le_mul_of_nonneg_left hu.1 hk,mul_le_mul_of_nonneg_left hv.1 hs.1]
  · rw [Velocity.mix,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (mul_nonneg hk hu.2) (mul_nonneg hs.1 hv.2)

namespace Shell

def Good (η : ℝ) (x y u v : E) : Prop := -η*‖y-x‖^2 ≤ ⟪y-x,v-u⟫

theorem Good.symm (h : Good η x y u v) : Good η y x v u := by
  unfold Good
  rw [← neg_sub y x,← neg_sub v u,norm_neg,inner_neg_left,inner_neg_right,neg_neg]
  exact h

private theorem mix_same (h : 0 ≤ η)
    (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t)
    (h₁ : Good η x y u w) (h₂ : Good η x y v z)
    (hu : Near F ε x u) (hz : Near F ε y z) :
    -η*‖y-x‖^2 - ε*((t-s)*(‖x‖+‖y‖))*‖y-x‖ ≤ ⟪y-x,mix t w z-mix s u v⟫ := by
  have he : mix t w z-mix s u v =
      (1-t) • (w-u) + s • (z-v) + (t-s) • (z-u) := by
    unfold mix
    module
  rw [he,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right]
  have hp : 0 ≤ (1+η)*‖y-x‖^2 :=
    mul_nonneg (add_nonneg zero_le_one h) (sq_nonneg _)
  unfold Good at h₁ h₂
  have hk := sub_nonneg.mpr hst
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left h₂ hs,mul_le_mul_of_nonneg_left (hu.step hz) hk,
    mul_nonneg hk hp]

private theorem mix_next (h : 0 ≤ η)
    (hs : s ≤ 1) (ht : 0 ≤ t) (hst : t ≤ s)
    (h₁ : Good η x y v w) (hu : Near F ε x u) (hv : Near F ε x v)
    (hw : Near F ε y w) (hz : Near F ε y z) :
    -η*‖y-x‖^2 - ε*((1+t-s)*(‖x‖+‖y‖))*‖y-x‖ ≤ ⟪y-x,mix t w z-mix s u v⟫ := by
  have he : mix t w z-mix s u v =
      (s-t) • (w-v) + (1-s) • (w-u) + t • (z-v) := by
    unfold mix
    module
  rw [he,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right]
  have hp : 0 ≤ (1+η)*‖y-x‖^2 :=
    mul_nonneg (add_nonneg zero_le_one h) (sq_nonneg _)
  unfold Good at h₁
  have hk := sub_nonneg.mpr hs
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hst),
    mul_le_mul_of_nonneg_left (hu.step hw) hk,
    mul_le_mul_of_nonneg_left (hv.step hz) ht,mul_nonneg (add_nonneg hk ht) hp]

def blend (a : ℝ) (U : ℤ → E) : E := mix (a-⌊a⌋) (U ⌊a⌋) (U (⌊a⌋+1))

theorem floor_bounds (a : ℝ) : a-⌊a⌋ ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le _),by linarith only [Int.lt_floor_add_one a]⟩

theorem near_blend {a : ℝ} {U : ℤ → E}
    (h : ∀ i : ℤ, |a-i| ≤ 1 → Near F ε x (U i)) :
    Near F ε x (blend a U) := by
  obtain ⟨h₁,h₂⟩ := floor_bounds a
  exact (h _ (by rw [abs_le]; constructor <;> linarith)).mix
    (h (⌊a⌋+1) (by rw [Int.cast_add,Int.cast_one,abs_le]; constructor <;> linarith)) ⟨h₁,h₂⟩

variable {a b A : ℝ} {U V : ℤ → E}

private theorem adjacent (h : 0 ≤ η) (ha : a ≤ b) (hb : b-a < 1)
    (hu : ∀ i : ℤ, |a-i| ≤ 1 → Near F ε x (U i))
    (hv : ∀ i : ℤ, |b-i| ≤ 1 → Near F ε y (V i))
    (hg : ∀ i : ℤ, |a-i| ≤ 1 → |b-i| ≤ 1 → Good η x y (U i) (V i)) :
    -η*‖y-x‖^2 - ε*((b-a)*(‖x‖+‖y‖))*‖y-x‖ ≤ ⟪y-x,blend b V-blend a U⟫ := by
  obtain ⟨ha₁,ha₂⟩ := floor_bounds a
  obtain ⟨hb₁,hb₂⟩ := floor_bounds b
  have ha₃ : |a-⌊a⌋| ≤ (1:ℝ) := by rw [abs_le]; constructor <;> linarith
  have hb₃ : |b-⌊b⌋| ≤ (1:ℝ) := by rw [abs_le]; constructor <;> linarith
  have ha₄ : |a-↑(⌊a⌋+1:ℤ)| ≤ (1:ℝ) := by
    rw [Int.cast_add,Int.cast_one,abs_le]; constructor <;> linarith
  have hb₄ : |b-↑(⌊b⌋+1:ℤ)| ≤ (1:ℝ) := by
    rw [Int.cast_add,Int.cast_one,abs_le]; constructor <;> linarith
  have h₀ : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono ha
  have h₁ : ⌊b⌋ < ⌊a⌋ + 2 := Int.floor_lt.mpr (by
    rw [Int.cast_add,Int.cast_ofNat]; linarith)
  unfold blend
  by_cases he : ⌊b⌋ = ⌊a⌋
  · rw [he] at hb₂ hb₃ hb₄ ⊢
    have hk := mix_same h ha₁ hb₂ (by linarith) (hg _ ha₃ hb₃)
      (hg _ ha₄ hb₄) (hu _ ha₃) (hv _ hb₄)
    rwa [sub_sub_sub_cancel_right] at hk
  have he' : ⌊b⌋ = ⌊a⌋ + 1 := by omega
  have hg' := hg _ ha₄ (by rwa [← he'])
  rw [← he'] at ha₄ hg' ⊢
  have heq : (⌊b⌋:ℝ) = (⌊a⌋:ℝ)+1 := by rw [he',Int.cast_add,Int.cast_one]
  have hk := mix_next h ha₂ hb₁ (by linarith) hg' (hu _ ha₃) (hu _ ha₄)
    (hv _ hb₃) (hv _ hb₄)
  rwa [show 1+(b-⌊b⌋)-(a-⌊a⌋) = b-a by linarith] at hk

theorem estimate (h : 0 ≤ η)
    (hu : ∀ i : ℤ, |a-i| ≤ 1 → Near F ε x (U i))
    (hv : ∀ i : ℤ, |b-i| ≤ 1 → Near F ε y (V i))
    (hg : ∀ i : ℤ, |a-i| ≤ 1 → |b-i| ≤ 1 → Good η x y (U i) (V i)) :
    -η*‖y-x‖^2 - ε*(min 1 |b-a| *(‖x‖+‖y‖))*‖y-x‖ ≤
      ⟪y-x,blend b V-blend a U⟫ := by
  rcases le_or_gt 1 |b-a| with hs|hs
  · rw [min_eq_left hs,one_mul]
    have hp := mul_nonneg (add_nonneg zero_le_one h) (sq_nonneg ‖y-x‖)
    linarith only [hp,(near_blend hu).step (near_blend hv)]
  rw [min_eq_right hs.le]
  rcases le_total a b with hab|hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hs ⊢
    exact adjacent h hab hs hu hv hg
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab)] at hs ⊢
  have hk := adjacent h hab hs hv hu (fun i h₁ h₂ => (hg i h₂ h₁).symm)
  rwa [← neg_sub y x,← neg_sub (blend b V) (blend a U),norm_neg,
    inner_neg_left,inner_neg_right,neg_neg,add_comm ‖y‖] at hk

theorem good_blend (h : 0 ≤ η) (he : 0 ≤ ε)
    (ha : min 1 |b-a| *(‖x‖+‖y‖) ≤ A*‖y-x‖)
    (hu : ∀ i : ℤ, |a-i| ≤ 1 → Near F ε x (U i))
    (hv : ∀ i : ℤ, |b-i| ≤ 1 → Near F ε y (V i))
    (hg : ∀ i : ℤ, |a-i| ≤ 1 → |b-i| ≤ 1 → Good η x y (U i) (V i)) :
    Good (η+ε*A) x y (blend a U) (blend b V) := by
  unfold Good
  refine le_trans ?_ (estimate h hu hv hg)
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha he) (norm_nonneg (y-x))]

end Shell
end UniqueCFT.Rigidity.Velocity
end
