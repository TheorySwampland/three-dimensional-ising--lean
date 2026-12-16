module

public import UniqueCFT.Analysis.Rigidity.Ward.Recurrence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel

/-! Extract the resonant channel of a short-distance expansion by
sampling along one discrete dilation orbit. Any channels with other
energies, even ones that grow without bound, are removed exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter Finset
open scoped Topology

variable {ι X V : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem critical_zero {q : ι → ℝ} {m : ι → ℕ} {a : ι}
    (hq : ∀ i, q i = 1 ↔ i = a) {u : ι → ℕ → V}
    (hu : ∀ i, Order (q i) (m i) (u i))
    (ht : Tendsto (∑ i, u i) atTop (𝓝 0)) : u a = 0 := by
  classical
  have ha := hu a
  rw [(hq a).mpr rfl] at ha
  refine principal_zero (s := univ.erase a) (q := q) (m := m)
    (fun i hi he => (mem_erase.mp hi).1 ((hq i).mp he)) (u := u)
    (fun i _ => hu i) ha ?_
  rw [add_sum_erase _ _ (mem_univ a)]
  exact ht

def Expands (K : X → V) (c : ι → X → V) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ ∀ z, 0 < ‖z‖ → ‖z‖ < r → ‖K z - ∑ i, c i z‖ ≤ C

def sample (r : ℝ) (z : X) (g : X → V) (n : ℕ) : V :=
  (r^n)^3 • g (r^n • z)

variable {K K' : X → V} {c c' : ι → X → V} {r : ℝ} {z z' : X}

theorem Expands.limit (h : Expands K c) (hr : r ∈ Set.Ioo 0 1) (hz : z ≠ 0) :
    Tendsto (sample r z K - ∑ i, sample r z (c i)) atTop (𝓝 0) := by
  obtain ⟨R,C,hR,h⟩ := h
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2
  have hs : Tendsto (fun n : ℕ => r^n • z) atTop (𝓝 0) := by
    simpa using! he.smul_const z
  have hb := (he.pow 3).mul_const C
  rw [zero_pow (by decide : 3 ≠ 0),zero_mul] at hb
  apply squeeze_zero_norm' _ hb
  filter_upwards [(hs.norm.eventually (gt_mem_nhds (by simpa using hR : ‖(0:X)‖ < R)))]
    with n hn
  rw [Pi.sub_apply,Finset.sum_apply]
  simp only [sample,← Finset.smul_sum,← smul_sub,norm_smul,Real.norm_of_nonneg
    (pow_nonneg (pow_nonneg hr.1.le _) 3)]
  exact mul_le_mul_of_nonneg_left
    (h _ (norm_pos_iff.mpr (smul_ne_zero (pow_ne_zero _ hr.1.ne') hz)) hn)
    (pow_nonneg (pow_nonneg hr.1.le _) _)

theorem critical_equal {q : ι → ℝ} {m : ι → ℕ} {a : ι}
    (hq : ∀ i, q i = 1 ↔ i = a) (hr : r ∈ Set.Ioo 0 1) (hz : z ≠ 0) (hz' : z' ≠ 0)
    (h : Expands K c) (h' : Expands K' c')
    (hu : ∀ i, Order (q i) (m i) (sample r z (c i)))
    (hu' : ∀ i, Order (q i) (m i) (sample r z' (c' i)))
    (he : ∀ᶠ n : ℕ in atTop, K (r^n • z) = K' (r^n • z')) : c a z = c' a z' := by
  have ht := (h'.limit hr hz').sub (h.limit hr hz)
  rw [sub_zero] at ht
  have hb : Tendsto (∑ i, (sample r z (c i) - sample r z' (c' i))) atTop (𝓝 0) := by
    rw [sum_sub_distrib]
    refine ht.congr' ?_
    filter_upwards [he] with n hn
    simp only [Pi.sub_apply,sample,hn]
    abel
  have hd := congrFun (critical_zero hq (fun i => (hu i).sub (hu' i)) hb) 0
  simpa [sample,sub_eq_zero] using hd

end UniqueCFT.Rigidity.Ward
end
