module

public import UniqueCFT.Selection.ChartGerm
public import UniqueCFT.Analysis.Scaling.Assemble
public import UniqueCFT.Analysis.Rigidity.Extension

/-! Passing from a derivative on pairs of physical samples to the
local energy. The obstruction is confined to the finite-dimensional
eigenspace at one. In its absence no hypotheses on nonlinear center
terms are needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Scaling Selection
open scoped Topology Classical ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {T U : E → E} {q : E}

def zeroCenter {f : E → E} (h : ∀ᶠ y in 𝓝 (0 : E), f y = 0) : Center f where
  H := fun _ => 0
  p := 1/2
  a := 1
  b := 1
  L := 1
  half := le_rfl
  lt_one := by norm_num
  pos := one_pos
  slope_pos := one_pos
  cost_pos := one_pos
  slope := by
    filter_upwards [h] with y hy
    rw [hy,abs_zero,Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0),norm_zero,mul_zero]
  gain := by
    filter_upwards [(continuous_fst.tendsto ((0:E),(0:E))).eventually h] with y hy
    rw [hy,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_self]
    exact sub_nonpos.mpr (mul_nonneg zero_le_one (sq_nonneg _))

namespace Germ

variable [CompleteSpace E] (M : Germ T q)

theorem energy_of_trivial (hu : ∀ᶠ y in 𝓝 q, y ∈ D → T y = U y)
    (h : ∀ᶠ y in 𝓝 (0 : M.Base), M.drift y = 0) : EnergyAt D U q :=
  M.energy (zeroCenter h) hu

theorem energy_of_nonresonant (hu : ∀ᶠ y in 𝓝 q, y ∈ D → T y = U y)
    (h : ∀ x, M.A x = x → x = 0) : EnergyAt D U q := by
  refine M.energy_of_trivial hu (.of_forall fun y => ?_)
  apply Subtype.ext
  obtain ⟨z,hz⟩ := (M.drift y).property
  change M.split.center z = (M.drift y : E) at hz
  exact hz.symm.trans (h _ (M.split.fixed z))

end Germ

variable {J : ℕ → Type*} [∀ n, Fintype (J n)]

abbrev TableSpace (J : ℕ → Type*) [∀ n, Fintype (J n)] :=
  lp (fun n => J n → ℝ) ∞

variable {K : Set (TableSpace J)} {V : TableSpace J → TableSpace J}
    {p : TableSpace J} {A : TableSpace J →L[ℝ] TableSpace J}
    {φ : TableSpace J →L[ℝ] E} {s : Finset ℝ}

theorem germ_of_expansion (hp : p ∈ K) (hV : V p = p)
    (hd : HasFDerivAtFilter V A (𝓝[K] p ×ˢ 𝓝[K] p)) (ha : IsCompactOperator A)
    (hk : ∀ x, φ x = 0 → Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 0))
    (hs : ∀ r ∈ s, 1 ≤ r)
    (he : ∀ x, ∃ c : ℝ → E, Tendsto
      (fun n : ℕ => φ ((A^n) x) - ∑ r ∈ s, r^n • c r) atTop (𝓝 0)) :
    ∃ (W : TableSpace J → TableSpace J) (M : Germ W p), M.A = A ∧
      ∀ᶠ y in 𝓝 p, y ∈ K → W y = V y := by
  obtain ⟨W,hW,h⟩ := extend_strict hp hd
  obtain ⟨S⟩ := split_of_expansion ha hk hs he
  exact ⟨W,⟨A,S,(h.self_of_nhds hp).trans hV,ha,hW⟩,rfl,h⟩

theorem energy_of_expanding (hp : p ∈ K) (hV : V p = p)
    (hd : HasFDerivAtFilter V A (𝓝[K] p ×ˢ 𝓝[K] p)) (ha : IsCompactOperator A)
    (hk : ∀ x, φ x = 0 → Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 0))
    (hs : ∀ r ∈ s, 1 < r)
    (he : ∀ x, ∃ c : ℝ → E, Tendsto
      (fun n : ℕ => φ ((A^n) x) - ∑ r ∈ s, r^n • c r) atTop (𝓝 0)) : EnergyAt K V p := by
  obtain ⟨W,hW,h⟩ := extend_strict hp hd
  obtain ⟨R⟩ := resolve ha hk (fun r hr => (hs r hr).le) he
  let M : Germ W p := ⟨A,R.split ha,(h.self_of_nhds hp).trans hV,ha,hW⟩
  have hc : Resolution.central s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr =>
    (hs r (Finset.mem_filter.mp hr).1).ne' (Finset.mem_filter.mp hr).2
  apply M.energy_of_nonresonant h
  intro x hx
  have hx' := (center_of_fixed M.split hx).symm
  change x = R.project (Resolution.central s) x at hx'
  simpa only [hc,Resolution.project_apply,Finset.sum_empty] using hx'

end UniqueCFT.Rigidity
end
