module

public import UniqueCFT.Analysis.Rigidity.Profile.Rapid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A single input slot may grow at any fixed polynomial rate in
the mesh. On a fixed lattice configuration the rapid approximation
of the operator absorbs that growth before evaluating the slot. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter
open scoped Topology

variable {ι V E W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {b : ℕ} {δ : Gap ι} {C : V ≃L[ℝ] V} {f : Grid ι → V}
    {x : Point ι} {y : ℕ → Grid ι}

theorem Scheme.exact_rate (h : Scheme b δ C f) (hx : x ∈ δ.region)
    (hy : ∀ᶠ n in atTop, site b n (y n) = x) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      ‖normalized C f n (y n) - kernel b C f x‖ ≤ K / ((b:ℝ)^n)^N := by
  obtain ⟨K,hK,hb⟩ := h.rapid 2 2 N
  have ha : 0 < δ.val x := hx
  have ht := tendsto_pow_atTop_atTop_of_one_lt (base_one h.base)
  refine ⟨K,hK,?_⟩
  filter_upwards [hy,ht.eventually (eventually_ge_atTop (1+‖x‖)),
    ht.eventually (eventually_ge_atTop (1/δ.val x)),
    ht.eventually (eventually_ge_atTop (1/(δ.val x)^2))] with n hn h₁ h₂ h₃
  let H := (b:ℝ)^n
  have hp : 0 < H := pow_pos (base_pos h.base) _
  have he : realPoint (y n) = H • x := (realPoint_site h.base n (y n)).trans (by rw [hn])
  have hu : extent (y n) ≤ H^2 := by
    rw [sq]
    exact (extent_of_scale (one_le_pow₀ (base_one h.base).le) _ he).trans
      (mul_le_mul_of_nonneg_right h₁ hp.le)
  have hv : δ.val (realPoint (y n)) = H * δ.val x := by rw [he,δ.scale _ hp]
  have hs : 1 ≤ δ.val (realPoint (y n)) := by
    rw [hv]
    exact (div_le_iff₀ ha).mp h₂
  have hd : H ≤ δ.val (realPoint (y n))^2 := by
    rw [hv,mul_pow,sq H,mul_assoc]
    exact le_mul_of_one_le_right hp.le ((div_le_iff₀ (pow_pos ha 2)).mp h₃)
  have hu' := hb n (y n) hu hs hd
  rwa [hn,dist_eq_norm] at hu'

theorem Scheme.growing_slot (h : Scheme b δ C f) (hx : x ∈ δ.region)
    (hy : ∀ᶠ n in atTop, site b n (y n) = x)
    (P : V →L[ℝ] E →L[ℝ] W) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (U : ℕ → E) (hu : ∃ Q : ℕ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ᶠ k in atTop, ‖U k‖ ≤ L * ((b:ℝ)^(n k))^Q) :
    Tendsto (fun k => P (normalized C f (n k) (y (n k))) (U k) -
      P (kernel b C f x) (U k)) atTop (𝓝 0) := by
  obtain ⟨Q,L,hL,hh⟩ := hu
  obtain ⟨K,hK,hb⟩ := h.exact_rate hx hy (Q+1)
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (base_one h.base)).comp hn
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop ht (a := ‖P‖ * K * L))
  filter_upwards [hh,hn.eventually hb] with k hk he
  rw [← sub_apply,←map_sub]
  let H := (b:ℝ)^(n k)
  have hp : 0 < H := pow_pos (base_pos h.base) _
  refine ((P _).le_opNorm _).trans ?_
  refine (mul_le_mul ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
    hk (norm_nonneg _) (by positivity)).trans_eq ?_
  change ‖P‖ * (K/H^(Q+1)) * (L*H^Q) = ‖P‖ * K * L / H
  rw [pow_succ]
  field_simp

end UniqueCFT.Rigidity.Profile
end
