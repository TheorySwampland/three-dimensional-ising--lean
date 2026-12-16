module

public import UniqueCFT.Analysis.Rigidity.Profile.Clip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recenter at all real configurations whose separation is at least
one. Weighting the rows by the separation to the requested order keeps
a common position exponent for every derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {b h p Q : ℕ} {L D K M S R X : ℝ}

private theorem cancel_weight (hp : p ≤ h) (hX : 1 ≤ X) (hS : 0 < S)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hM : 0 ≤ M) (hR : 0 < R) :
    (X^p/S^Q*L)*K*(M*S)^Q/(X/R)^h ≤ L*K*M^Q*R^h := by
  have hx := zero_lt_one.trans_le hX
  have hm := pow_le_pow_right₀ hX hp
  calc
    _ = L*K*M^Q*R^h*(X^p/X^h) := by
      rw [mul_pow,div_pow]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (pow_pos hx h)).mpr hm)

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] {δ : Gap ι}

def remote (δ : Gap ι) := {x | 1 ≤ δ.val x}

def weight (δ : Gap ι) (Q p : ℕ) (x : Point ι) := δ.val x^p / size x^Q

theorem weight_pos (Q p : ℕ) (x : remote δ) : 0 < weight δ Q p x.val := by
  have hx := zero_lt_one.trans_le (show 1 ≤ δ.val x.val from x.property)
  exact div_pos (pow_pos hx _) (pow_pos (size_pos _) _)

theorem Growth.weighted {G : Grid ι → V} {g : Table ι (remote δ) V} {c : ℝ}
    (hg : Growth δ Q h G) (hb : 2 ≤ b) (hc : Stable δ c) (hp : p ≤ h)
    (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hr : ∀ (x : remote δ) n z,
      ‖g x n z‖ ≤ (weight δ Q p x.val*L)*D^n*‖G z‖) :
    Decay (mesh hb (Subtype.val : remote δ → Point ι))
      (D*(b:ℝ)^Q/(b:ℝ)^h) g := by
  obtain ⟨K,hK,hG⟩ := hg
  intro m
  let R := 1+c*((m:ℝ)+1)
  let M := (m:ℝ)+2
  have hR : 0 < R := by have := hc.1; unfold R; positivity
  have hM : 0 < M := by unfold M; positivity
  have hB := base_pos hb
  refine ⟨L*K*M^Q*R^h,by positivity,fun x n z hz => ?_⟩
  have hX : 1 ≤ δ.val x.val := x.property
  have hx := zero_lt_one.trans_le hX
  have hS := size_pos x.val
  have hw := weight_pos Q p x
  obtain ⟨he,hd⟩ := hc.band hb (show Band m (cell b n x.val) z from hz)
  have hh : δ.val x.val/R*(b:ℝ)^n ≤ spacing δ z := by
    rw [div_mul_eq_mul_div,div_le_iff₀' hR]
    exact hd
  have h₁ : ‖G z‖ ≤ K*(M*size x.val*(b:ℝ)^n)^Q/(δ.val x.val/R*(b:ℝ)^n)^h := by
    apply ((le_div_iff₀ (pow_pos (spacing_pos δ z) h)).mpr (hG z)).trans
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (extent_pos z).le he _) hK)
      (by positivity) (pow_le_pow_left₀ (by positivity) hh _)
  apply ((hr x n z).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans
  rw [regroup]
  exact mul_le_mul_of_nonneg_right
    (cancel_weight hp hX hS hL hK hM.le hR) (by positivity)

omit [Fintype ι] in
theorem Decay.weaken {J : Type*} {t : Tower ι J b} {g : Table ι J V} {a r : ℝ}
    (h : Decay t a g) (ha : 0 ≤ a) (hr : a ≤ r) : Decay t r g := by
  intro m
  obtain ⟨K,hK,hu⟩ := h m
  exact ⟨K,hK,fun j n z hz => (hu j n z hz).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hr n) hK)⟩

end UniqueCFT.Rigidity.Profile
end
