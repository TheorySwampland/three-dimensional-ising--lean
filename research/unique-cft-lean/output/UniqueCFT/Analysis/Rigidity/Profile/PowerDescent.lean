module

public import UniqueCFT.Analysis.Rigidity.Profile.PowerRefine
public import UniqueCFT.Analysis.Rigidity.Profile.RadialAbsorb
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Descend from an unspecified high difference to a prescribed
mixed difference. Refinement cancels the loss in the separation
weight. The same position exponent absorbs the transfer operator at
every step of this descent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ρ : Grid ι → ℝ} {Q d b : ℕ} {f : Grid ι → V}
    {C : V ≃L[ℝ] V} {l : List ι}

omit [Fintype ι] in
theorem StencilWeight.coarse (hw : StencilWeight b ρ) (hb : 2 ≤ b)
    (C : V ≃L[ℝ] V) (y : Grid ι) (v : V) {k : ℕ} (hk : d ≤ k) :
    ρ y^d * ‖((b:ℝ)^k)⁻¹ • C v‖ ≤ ‖C.toContinuousLinearMap‖*(ρ (parent b y)^d * ‖v‖) := by
  have hb' := base_pos hb
  have he : ρ y^d ≤ (b:ℝ)^k * ρ (parent b y)^d := by
    refine (pow_le_pow_left₀ (hw.pos _).le (hw.parent_le y) d).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (base_one hb).le hk)
      (pow_nonneg (hw.pos _).le _)
  rw [norm_smul_of_nonneg (by positivity),← mul_assoc]
  have ht : ρ y^d * ((b:ℝ)^k)⁻¹ ≤ ρ (parent b y)^d := by
    rw [← div_eq_mul_inv,div_le_iff₀' (by positivity)]
    exact he
  exact (mul_le_mul ht (C.toContinuousLinearMap.le_opNorm v) (norm_nonneg _)
    (pow_nonneg (hw.pos _).le _)).trans_eq (by ring)

variable [DecidableEq ι]

theorem StencilWeight.descend (hw : StencilWeight b ρ) (hb : 2 ≤ b)
    (hq : ‖C.toContinuousLinearMap‖*(3/4)^Q ≤ 1/2) (hp : d ≤ l.length)
    (hd : AtPower ρ Q d (drift b C f)) (hh : ∀ i, AtPower ρ Q d (diff (i::l) f)) :
    AtPower ρ Q d (diff l f) := by
  obtain ⟨D,hD,he⟩ := hw.refine_error hb hd hh
  apply parent_absorb hb (norm_nonneg _) hD hq
  intro y hy
  have hc := hw.coarse hb C y (diff l f (parent b y)) hp
  have hr := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (diff l f y)
    (((b:ℝ)^l.length)⁻¹ • C (diff l f (parent b y)))) (pow_nonneg (hw.pos y).le d)
  rw [mul_add] at hr
  exact hr.trans ((add_le_add (he y hy) hc).trans_eq (add_comm _ _))

theorem StencilWeight.upgrade (hw : StencilWeight b ρ) (hb : 2 ≤ b)
    (hd : ∃ P : ℕ, ∀ p, AtPower ρ P p (drift b C f))
    (hh : ∃ P : ℕ, ∀ p i, ∃ n : ℕ, AtPower ρ P p (diff (List.replicate n i) f)) :
    ∃ Q : ℕ, ∀ l : List ι, AtPower ρ Q l.length (diff l f) := by
  obtain ⟨P,hP⟩ := hd
  obtain ⟨R,hR⟩ := hh
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_mul ‖C.toContinuousLinearMap‖
  rw [mul_zero] at ht
  obtain ⟨Q,hQ,hQ'⟩ := ((eventually_ge_atTop (max P R)).and
    (ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2))).exists
  refine ⟨Q,fun l => ?_⟩
  let d := l.length
  have he : AtPower ρ Q d (drift b C f) := (hP d).grow (le_max_left _ _ |>.trans hQ)
  obtain ⟨m,hm⟩ := hw.long (hR d)
  have hs (n : ℕ) (s : List ι) (h₁ : d ≤ s.length) (h₂ : m < s.length+n) :
      AtPower ρ Q d (diff s f) := by
    induction n generalizing s with
    | zero => exact (hm s h₂).grow ((le_max_right _ _).trans hQ)
    | succ n ih =>
      apply hw.descend hb hQ' h₁ he
      intro i
      exact ih (i::s) (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega)
  exact hs (m+1) l le_rfl (by omega)

end UniqueCFT.Rigidity.Profile
end
