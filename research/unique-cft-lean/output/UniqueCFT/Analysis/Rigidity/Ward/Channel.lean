module

public import UniqueCFT.Analysis.Rigidity.Ward.Critical
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Expansion
import Mathlib.Tactic.Positivity

/-! Pointwise extraction of one energy-three coefficient from the
full short-distance expansion. We keep every lower channel in the
expansion through the finite-difference argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config Vector extend place)
open Filter

variable {ι α V : Type*} [Fintype α] {W : α → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Expands.smul {K : Vector → V} {G : ∀ i, Vector → W i}
    {L : ∀ i, W i →L[ℝ] V} (h : Expands K (fun i z => L i (G i z))) (a : ℝ) :
    Expands (fun z => a • K z) (fun i z => (a • L i) (G i z)) := by
  obtain ⟨R,C,hR,h⟩ := h
  refine ⟨R,‖a‖*C,hR,fun z hz hr => ?_⟩
  simp only [smul_apply,← Finset.smul_sum,← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_left (h z hz hr) (norm_nonneg _)

theorem expands_of_short {x : Config ι} {i : ι} {K : Config (Option ι) → V}
    {G : ∀ a, Vector → W a} {T : ∀ a, Config ι → W a →L[ℝ] V}
    {M : ℕ} {S : Set (Config ι)} (hx : x ∈ S)
    (h : ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ y ∈ S, ∀ z : Vector, 0 < ‖z‖ → ‖z‖ < r →
      ‖K (extend y (place y i+z)) - ∑ a, T a y (G a z)‖ ≤ C*‖z‖^M) :
    Expands (fun z => K (extend x (place x i+z))) (fun a z => T a x (G a z)) := by
  obtain ⟨r,C,hr,hC,h⟩ := h
  exact ⟨r,C*r^M,hr,fun z hz hz' => (h x hx z hz hz').trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hz'.le M) hC)⟩

structure Channels (a : α) (G : ∀ i, Vector → W i) where
  r : ℝ
  ratio : r ∈ Set.Ioo 0 1
  T : ∀ i, W i →L[ℝ] W i
  q : α → ℝ
  m : α → ℕ
  scale : ∀ i z, z ≠ 0 → G i (r • z) = T i (G i z)
  order : ∀ i, (T i - q i • 1)^(m i) = 0
  critical : ∀ i, r^3 * q i = 1 ↔ i = a

variable {G : ∀ i, Vector → W i} {a : α}

theorem Channels.extract (h : Channels a G) {z z' : Vector} {K K' : Vector → V}
    {L L' : ∀ i, W i →L[ℝ] V}
    (hz : z ≠ 0) (hz' : z' ≠ 0) (hk : Expands K (fun i s => L i (G i s)))
    (hk' : Expands K' (fun i s => L' i (G i s)))
    (he : ∀ᶠ n : ℕ in atTop, K (h.r^n • z) = K' (h.r^n • z')) :
    L a (G a z) = L' a (G a z') :=
  critical_equal (q := fun i => h.r^3 * h.q i) (m := h.m) h.critical h.ratio hz hz' hk hk'
    (fun i => Order.normalized hz h.ratio.1.ne' (h.order i) (h.scale i) (L i))
    (fun i => Order.normalized hz' h.ratio.1.ne' (h.order i) (h.scale i) (L' i)) he

end UniqueCFT.Rigidity.Ward
end
