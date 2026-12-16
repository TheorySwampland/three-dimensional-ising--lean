module

public import UniqueCFT.Analysis.Rigidity.Profile.Envelope
public import UniqueCFT.Analysis.Rigidity.Profile.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Discard unresolved configurations before estimating derivatives.
This changes finitely many rows at each separated argument and imposes
no bound on the original data at collisions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι V : Type*} [NormedAddCommGroup V] {b Q P p : ℕ}
    {δ : Gap ι} {f g : Grid ι → V} {z : Grid ι} {L : ℝ}

def clipped (δ : Gap ι) (f : Grid ι → V) (z : Grid ι) :=
  if 1 ≤ δ.val (realPoint z) then f z else 0

theorem diff_agree [DecidableEq ι] (l : List ι)
    (h : ∀ y, Block l.length z y → f y = g y) : diff l f z = diff l g z := by
  have hx : ‖diff l (fun y => f y - g y) z‖ ≤ 2^l.length*0 :=
    diff_bound l (fun y hy => by simp [h y hy])
  rw [diff_sub,mul_zero] at hx
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hx)

variable [Fintype ι]

def Growth (δ : Gap ι) (Q p : ℕ) (f : Grid ι → V) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖f z‖ * spacing δ z^p ≤ K*extent z^Q

theorem Control.mono (h : Control δ Q p f) (hQ : Q ≤ P) : Control δ P p f := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,fun z hz => (h z hz).trans ?_⟩
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hQ) hK)
      (pow_nonneg (zero_le_one.trans hz) _)

theorem Control.clip_value (h : Control δ Q 0 f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖clipped δ f z‖ ≤ K*extent z^Q := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,fun z => ?_⟩
  unfold clipped
  split
  next hz => simpa only [pow_zero,div_one] using h z hz
  rw [norm_zero]
  exact mul_nonneg hK (pow_nonneg (extent_pos z).le _)

theorem Control.clip_diff [DecidableEq ι] (hs : Stable δ L) (l : List ι)
    (h₀ : Control δ Q 0 f) (h : Control δ Q l.length (diff l f)) :
    Growth δ Q l.length (diff l (clipped δ f)) := by
  obtain ⟨D,hD,hd⟩ := h₀.clip_value
  obtain ⟨K,hK,hk⟩ := h
  let p := l.length
  let M := 2^p * D * (1+(p:ℝ))^Q * (1+L*p)^p
  refine ⟨max K M,le_max_of_le_left hK,fun z => ?_⟩
  by_cases hu : ∀ y, Block p z y → 1 ≤ δ.val (realPoint y)
  · have hz := hu z (Block.refl _ _)
    rw [diff_agree l (f := clipped δ f) (g := f) (fun y hy => ite_eq_left (hu y hy)),spacing,max_eq_right hz]
    exact ((le_div_iff₀ (pow_pos (zero_lt_one.trans_le hz) _)).mp (hk z hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (extent_pos z).le _))
  push Not at hu
  obtain ⟨y,hy,hm⟩ := hu
  have hl : spacing δ z ≤ 1 + L*p := by
    have hn := hs.point hy.distance
    rw [spacing,max_eq_left hm.le] at hn
    exact max_le (le_add_of_nonneg_right (mul_nonneg hs.1 (Nat.cast_nonneg _))) hn
  have hv (y : Grid ι) (hy : Block l.length z y) :
      ‖clipped δ f y‖ ≤ D*((1+(p:ℝ))*extent z)^Q :=
    (hd y).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (extent_pos y).le (size_near hy.distance) _) hD)
  have hz := extent_pos z
  refine (mul_le_mul (diff_bound l hv) (pow_le_pow_left₀ (spacing_pos _ _).le hl l.length)
    (pow_nonneg (spacing_pos _ _).le _) (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right K M) (pow_nonneg hz.le Q))
  unfold M
  rw [mul_pow]
  change (2:ℝ)^p * (D*((1+(p:ℝ))^Q*extent z^Q)) * (1+L*p)^p ≤ _
  exact le_of_eq (by ring)

variable [NormedSpace ℝ V] {C : V ≃L[ℝ] V}

theorem Control.clip_change (hb : 2 ≤ b) (h₀ : Control δ Q 0 f)
    (h : Control δ Q p (drift b C f)) :
    Growth δ Q p (drift b C (clipped δ f)) := by
  obtain ⟨D,hD,hd⟩ := h₀.clip_value
  obtain ⟨K,hK,hk⟩ := h
  refine ⟨max K (D*(b:ℝ)^Q),le_max_of_le_left hK,fun z => ?_⟩
  have hz' := extent_pos z
  by_cases hz : 1 ≤ δ.val (realPoint z)
  · have hu : 1 ≤ δ.val (realPoint (b • z)) := by
      rw [realPoint_smul,δ.scale _ (base_pos hb)]
      exact one_le_mul_of_one_le_of_one_le (base_one hb).le hz
    have he : drift b C (clipped δ f) z = drift b C f z := by
      rw [drift,clipped,clipped,ite_eq_left hu,ite_eq_left hz]
      rfl
    rw [he,spacing,max_eq_right hz]
    exact ((le_div_iff₀ (pow_pos (zero_lt_one.trans_le hz) _)).mp (hk z hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hz'.le _))
  have hm := extent_of_scale (base_one hb).le _ (realPoint_smul b z)
  rw [drift,show clipped δ f z = 0 from ite_eq_right hz,map_zero,sub_zero,spacing,
    max_eq_left (le_of_not_ge hz),one_pow,mul_one]
  refine ((hd _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (extent_pos _).le hm _) hD)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hz'.le Q))
  rw [mul_pow,extent]
  exact le_of_eq (by ring)

end UniqueCFT.Rigidity.Profile
end
