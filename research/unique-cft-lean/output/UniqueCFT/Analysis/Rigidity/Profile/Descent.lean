module

public import UniqueCFT.Analysis.Rigidity.Profile.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Descend in difference order. At each step the coarse contribution
contracts more quickly than the prescribed error. At the top step a
pure coordinate bound suffices, by counting repeated directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι J V : Type*} [DecidableEq ι] [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {b p : ℕ} {t : Tower ι J b} {a : ℝ} {f : Table ι J V}
    {l : List ι}

theorem descend (ha : ((b:ℝ)^l.length)⁻¹ < a) (h₀ : Initial t (delta l f))
    (he : Decay t a (defect b f)) (hh : ∀ i, Decay t a (delta (i::l) f)) :
    Decay t a (delta l f) := by
  let r := ((b:ℝ)^l.length)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have hp := hr.trans ha.le
  intro m
  obtain ⟨K,hk,hK⟩ := cost hp he hh m
  obtain ⟨M,hm,hM⟩ := h₀ m
  let W := max M (K/(a-r))
  have hw : 0 ≤ W := hm.trans (le_max_left _ _)
  have h₁ : K + r*W ≤ W*a := by
    have h₂ : K/(a-r) ≤ W := le_max_right _ _
    linarith only [(div_le_iff₀ (sub_pos.mpr ha)).mp h₂]
  refine ⟨W,hw,?_⟩
  intro j n
  induction n with
  | zero =>
    intro y hy
    rw [pow_zero,mul_one]
    exact (hM j y hy).trans (le_max_left _ _)
  | succ n ih =>
    intro y hy
    obtain ⟨x,hx,hxy⟩ := Band.parent t.base (t.nested j n) hy
    have h₂ : ‖r • delta l f j n x‖ ≤ r*(W*a^n) := by
      rw [norm_smul_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left (ih x hx) hr
    apply (norm_le_norm_sub_add _ (r • delta l f j n x)).trans
    refine (add_le_add (hK j n x y hx hxy) h₂).trans ?_
    change K*a^n + r*(W*a^n) ≤ W*a^(n+1)
    rw [←mul_assoc,←add_mul,pow_succ',←mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ (pow_nonneg hp n)

/-- Budget for the error of an order q difference. -/
def rate (b q : ℕ) := (3/4:ℝ) * ((b:ℝ)^q)⁻¹

theorem rate_nonneg (b q : ℕ) : 0 ≤ rate b q := by unfold rate; positivity

theorem rate_gap (hb : 2 ≤ b) {q d : ℕ} (hd : q < d) : ((b:ℝ)^d)⁻¹ < rate b q := by
  have h₂ : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by linarith only [h₂]
  have he : 2*(b:ℝ)^q ≤ (b:ℝ)^d := by
    refine (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hp.le q)).trans ?_
    rw [←pow_succ']
    exact pow_le_pow_right₀ (by linarith only [h₂]) hd
  refine (inv_anti₀ (by positivity) he).trans_lt ?_
  rw [rate,mul_inv]
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

theorem higher (h₀ : Initial t (delta l f))
    (he : Decay t (rate b l.length) (defect b f))
    (hp : ∀ i, Decay t (rate b l.length) (delta (List.replicate p i) f)) :
    ∀ i, Decay t (rate b l.length) (delta (i::l) f) := by
  have htop (s : List ι) (hs : Fintype.card ι * p < s.length) :
      Decay t (rate b l.length) (delta s f) := by
    obtain ⟨i,k,hk⟩ := repeated hs
    have hd : delta s f = delta k (delta (List.replicate p i) f) := by
      rw [←delta_append]
      funext j n
      exact diff_perm hk _
    rw [hd]
    exact (hp i).further k
  have h (m : ℕ) (s : List ι) (hs : l.length < s.length)
      (hd : Fintype.card ι * p < s.length + m) (hi : Initial t (delta s f)) :
      Decay t (rate b l.length) (delta s f) := by
    induction m generalizing s with
    | zero => exact htop s hd
    | succ m ih =>
      apply descend (rate_gap t.base hs) hi he
      intro i
      exact ih (i::s) (by simp; omega) (by simp; omega) (hi.further [i])
  exact fun i => h (Fintype.card ι*p) (i::l) (by simp) (by simp) (h₀.further [i])

end UniqueCFT.Rigidity.Profile
end
