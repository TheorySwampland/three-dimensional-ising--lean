module

public import UniqueCFT.Entropy.WordUniform
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bounded strong-star density for moving algebras

For a contraction `a`, twice the bounded transform of `a/2` leaves an
error of norm at most one quarter. Apply the same operation to the
rescaled error. Summing the successive corrections gives a uniform bound
of three, sufficient for internal matrix approximation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology Double

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S T : ℕ → VonNeumannAlgebra H} {X Y : VonNeumannAlgebra H} {a : H →L[ℂ] H}

/-- The approximable operators generate the required target algebra. -/
def Generated (S : ℕ → VonNeumannAlgebra H) (X : VonNeumannAlgebra H) : Prop :=
  ∀ a ∈ X, a ∈ ((limits S) : Set (H →L[ℂ] H)).centralizer.centralizer

theorem Generated.join_of (hx : ∀ x ∈ X, Approx S x) (hy : ∀ y ∈ Y, Approx S y) :
    Generated S (join X Y) := by
  intro z hz a ha
  have hc : a ∈ (join X Y).commutant := by
    rw [commutant_join]
    exact ⟨VonNeumannAlgebra.mem_commutant_iff.mpr (fun x h => ha x (hx _ h)),
      VonNeumannAlgebra.mem_commutant_iff.mpr (fun x h => ha x (hy _ h))⟩
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hc z hz).symm

theorem Matrices.generated_join (hs : Matrices atTop S X) (ht : Matrices atTop T Y) :
    Generated (fun n => join (S n) (T n)) (join X Y) :=
  Generated.join_of
    (fun a ha => Approx.mono (hs.recover a ha) (fun _ => le_join_left _ _))
    (fun a ha => Approx.mono (ht.recover a ha) (fun _ => le_join_right _ _))

theorem Generated.unit_approx (h : Generated S X) (n : ℕ) (ha : a ∈ X) (hn : ‖a‖ ≤ 1) :
    ∃ b, Uniform S 3 b ∧ ‖a - b‖ ≤ (1/4 : ℝ) ^ n := by
  induction n generalizing a with
  | zero =>
    exact ⟨0, Uniform.zero S (by norm_num), by simpa using hn⟩
  | succ n ih =>
    let u := (1/2 : ℝ) • a
    let r := (4 : ℝ) • (a - (2 : ℝ) • clip u)
    have hu : u ∈ X := Uniform.smul_mem_real ha _
    have hr : r ∈ X := Uniform.smul_mem_real
      (sub_mem ha (Uniform.smul_mem_real (clip_mem hu) _)) _
    have hru : ‖u - clip u‖ ≤ (1/2 : ℝ) ^ 3 := by
      apply (clip_error _).trans
      apply pow_le_pow_left₀ (norm_nonneg _) _ 3
      unfold u
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      linarith only [hn]
    have hr₀ : ‖r‖ ≤ 1 := by
      have e : r = (8 : ℝ) • (u - clip u) := by unfold r u; module
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<8)]
      linarith only [hru]
    obtain ⟨b, hb, he⟩ := ih hr hr₀
    have h₁ := (Uniform.clip_of_mem (h u hu)).smul (by norm_num : (0 : ℝ) < 2)
    have h₂ := hb.smul (by norm_num : (0 : ℝ) < 1/4)
    refine ⟨_, (h₁.add h₂).mono (by norm_num), ?_⟩
    have e : a - ((2 : ℝ) • clip u + (1/4 : ℝ) • b) = (1/4 : ℝ) • (r - b) := by
      unfold r
      module
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/4), pow_succ']
    exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem Generated.unit (h : Generated S X) (ha : a ∈ X) (hn : ‖a‖ ≤ 1) :
    Uniform S 3 a := by
  choose f hf he using fun n => Generated.unit_approx h n ha hn
  have ht := squeeze_zero_norm he
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  apply Uniform.of_tendsto hf
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := a)).sub ht

theorem Generated.uniform (h : Generated S X) (ha : a ∈ X) :
    Uniform S (‖a‖ * 3) a := by
  rcases (norm_nonneg a).eq_or_lt with hz | hp
  · rw [norm_eq_zero.mp hz.symm]
    exact Uniform.zero _ (by simp)
  have he : ‖‖a‖⁻¹ • a‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  simpa only [smul_inv_smul₀ hp.ne'] using
    (Generated.unit h (Uniform.smul_mem_real ha _) he).smul hp

end UniqueCFT.Entropy.PulseWord.Algebra
end
