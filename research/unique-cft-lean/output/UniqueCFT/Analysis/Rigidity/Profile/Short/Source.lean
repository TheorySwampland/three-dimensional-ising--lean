module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Rapid
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At bounded physical positions and lattice separation at least
T/2, normalized lattice readings grow at most polynomially in T and
agree with the limiting kernel to arbitrary inverse powers of T. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

open Filter
open scoped Topology

variable {ι V J : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b d : ℕ} {δ : Gap ι} {l : Filter J} {k : J → ℕ} {u : J → Grid ι}
    {A : ℝ}

structure Source (b : ℕ) (δ : Gap ι) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  C : V ≃L[ℝ] V
  f : Grid ι → V
  law : Scheme b δ C f

namespace Source

variable (s : Source b δ V)

def value := kernel b s.C s.f

def entry := normalized s.C s.f

theorem realized : Realized b δ s.value := ⟨s.C,s.f,s.law,rfl⟩

theorem mesh_power [Nonempty ι] :
    ∃ q : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ n z, extent z ≤ ((b:ℝ)^n)^2 →
    1 ≤ δ.val (realPoint z) → ‖s.entry n z‖ ≤ D*((b:ℝ)^n)^q := by
  let T := s.C.symm.toContinuousLinearMap
  obtain ⟨Q,hQ⟩ := s.law.pure
  obtain ⟨D,hD,hd⟩ := hQ 0 (Classical.arbitrary ι)
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt ‖T‖ (base_one s.law.base)
  refine ⟨p+2*Q,D,hD,fun n z hu hz => ?_⟩
  have he : ‖s.f z‖ ≤ D*(((b:ℝ)^n)^2)^Q := by
    have hv := hd z hz
    rw [pow_zero,div_one] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (extent_pos z).le hu Q) hD)
  have ht : ‖T‖^n ≤ ((b:ℝ)^n)^p := (pow_le_pow_left₀ (norm_nonneg T) hp.le n).trans_eq
    (by rw [←pow_mul,←pow_mul,Nat.mul_comm])
  exact (norm_power T n (s.f z)).trans ((mul_le_mul ht he (norm_nonneg _) (by positivity)).trans_eq
    (by rw [pow_add,pow_mul]; ring))

end Source

omit [DecidableEq ι] in
theorem dimensions {k₀ : ℕ} (hb : 2 ≤ b) (hT : 4 ≤ (b:ℝ)^k₀) (hA : A ≤ (b:ℝ)^k₀)
    (z : Grid ι) (hs : size (site b (level d k₀) z) ≤ A)
    (hg : (b:ℝ)^k₀/2 ≤ (b:ℝ)^level d k₀ * δ.val (site b (level d k₀) z)) :
    extent z ≤ ((b:ℝ)^level d k₀)^2 ∧ 1 ≤ δ.val (realPoint z) ∧
      (b:ℝ)^level d k₀ ≤ δ.val (realPoint z)^(2*(d+1)) := by
  have hp := one_le_pow₀ (n := level d k₀) (base_one hb).le
  have h₁ := extent_of_scale hp z (realPoint_site hb _ z)
  have hl : (b:ℝ)^k₀ ≤ (b:ℝ)^level d k₀ := by
    rw [level_pow,pow_succ']
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [hT]))
  have hu : (b:ℝ)^k₀/2 ≤ δ.val (realPoint z) := by
    rw [realPoint_site hb (level d k₀),δ.scale _ (zero_lt_one.trans_le hp)]
    exact hg
  refine ⟨h₁.trans ?_,by linarith only [hu,hT],?_⟩
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (hs.trans (hA.trans hl)) (zero_le_one.trans hp)
  rw [level_pow,pow_mul (δ.val _)]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hu,hT]) _

theorem Source.compare [CompleteSpace V] [Nonempty ι] (s : Source b δ V)
    (hk : Tendsto k l atTop)
    (hw : ∀ᶠ j in l, size (site b (level d (k j)) (u j)) ≤ A ∧
      (b:ℝ)^(k j)/2 ≤ (b:ℝ)^level d (k j) * δ.val (site b (level d (k j)) (u j))) :
    Power l (fun j => (b:ℝ)^(k j)) (fun j => s.entry (level d (k j)) (u j)) ∧
    Rapid l (fun j => (b:ℝ)^(k j)) (fun j =>
      s.value (site b (level d (k j)) (u j)) - s.entry (level d (k j)) (u j)) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (base_one s.law.base)).comp hk
  have hl := (hw.and ((ht.eventually (eventually_ge_atTop 4)).and
    (ht.eventually (eventually_ge_atTop A)))).mono fun j h =>
    dimensions s.law.base (k₀ := k j) h.2.1 h.2.2 (u j) h.1.1 h.1.2
  constructor
  · obtain ⟨q,D,hD,hu⟩ := s.mesh_power
    refine ⟨(d+1)*q,D,hD,?_⟩
    filter_upwards [hl] with j hj
    simpa only [level_pow,pow_mul] using hu _ _ hj.1 hj.2.1
  intro p
  obtain ⟨K,hK,hp⟩ := s.law.rapid 2 (2*(d+1)) p
  refine ⟨K,hK,?_⟩
  filter_upwards [hl] with j hj
  rw [←dist_eq_norm,dist_comm]
  refine (hp _ _ hj.1 hj.2.1 hj.2.2).trans ?_
  have hd := base_pos s.law.base
  have hx := one_le_pow₀ (n := k j) (base_one s.law.base).le
  rw [level_pow]
  exact div_le_div_of_nonneg_left hK (by positivity)
    (pow_le_pow_left₀ (zero_le_one.trans hx) (by rw [pow_succ']; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)) p)

end UniqueCFT.Rigidity.Profile.Short
end
