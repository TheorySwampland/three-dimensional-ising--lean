module

public import UniqueCFT.Analysis.Rigidity.Profile.Gap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local estimates for the normalized table follow from polynomial
growth in lattice position, decay in lattice separation and a fixed
operator norm. The same normalization works for every mark count. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter Set Metric
open scoped Topology

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b Q p : ℕ} {a D L M r ρ : ℝ} {x : Point ι}
    {g : Data ι V} {δ : Gap ι} {F : Grid ι → V}

theorem norm_power (T : V →L[ℝ] V) (n : ℕ) (v : V) :
    ‖(T^n) v‖ ≤ ‖T‖^n * ‖v‖ := by
  induction n with
  | zero => rw [pow_zero,one_apply_eq_self,pow_zero,one_mul]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,pow_succ',mul_assoc]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem order_exists (hb : 2 ≤ b) (hr : 0 < ρ) (D : ℝ) (Q : ℕ) :
    ∃ p : ℕ, D*(b:ℝ)^Q/(b:ℝ)^p ≤ ρ := by
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (D*(b:ℝ)^Q/ρ) (base_one hb)
  exact ⟨p,(div_le_iff₀' (pow_pos (base_pos hb) p)).mpr ((div_lt_iff₀ hr).mp hp).le⟩

theorem regroup (L D K M a : ℝ) (b Q p n : ℕ) :
    L*D^n*(K*(M*(b:ℝ)^n)^Q/(a*(b:ℝ)^n)^p) =
      L*K*M^Q/a^p * (D*(b:ℝ)^Q/(b:ℝ)^p)^n := by
  have hx (p : ℕ) : ((b:ℝ)^n)^p = ((b:ℝ)^p)^n := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  simp only [div_pow,mul_pow,hx]
  ring

variable [Fintype ι]

def Control (δ : Gap ι) (Q p : ℕ) (F : Grid ι → V) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z, 1 ≤ δ.val (realPoint z) →
    ‖F z‖ ≤ K*(extent z)^Q/(δ.val (realPoint z))^p

omit [NormedSpace ℝ V] in
theorem Control.estimate (h : Control δ Q p F) (hb : 2 ≤ b)
    (ha : 0 < a) (hM : 0 < M)
    (hw : ∀ n (z : Grid ι), dist (site b n z) x < r →
      a*(b:ℝ)^n ≤ δ.val (realPoint z) ∧ extent z ≤ M*(b:ℝ)^n)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hg : ∀ n z, ‖g n z‖ ≤ L*D^n*‖F z‖)
    (hρ : D*(b:ℝ)^Q/(b:ℝ)^p ≤ ρ) : Estimate b g x r ρ := by
  obtain ⟨K,hK,hf⟩ := h
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (base_one hb)).const_mul_atTop ha
  refine ⟨L*K*M^Q/a^p,by positivity,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn z hz
  obtain ⟨h₁,h₂⟩ := hw n z hz
  have h₃ : ‖F z‖ ≤ K*(M*(b:ℝ)^n)^Q/(a*(b:ℝ)^n)^p := by
    refine (hf z (hn.trans h₁)).trans ?_
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (extent_pos z).le h₂ _) hK)
      (by have := base_pos hb; positivity) (pow_le_pow_left₀ (by positivity) h₁ _)
  refine ((hg n z).trans (mul_le_mul_of_nonneg_left h₃ (by positivity))).trans ?_
  rw [regroup]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ _) (by positivity)

end UniqueCFT.Rigidity.Profile
end
