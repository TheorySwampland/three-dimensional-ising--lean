module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Eliminate one real unknown from a finite family of weak
affine inequalities. All zero slopes are retained and every lower
bound is tested against every upper bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set

variable {ι : Type*} [Fintype ι]

private theorem finite_interval (L U : ι → Prop) (p : ι → ℝ)
    (h : ∀ i j, L i → U j → p i ≤ p j) :
    ∃ t : ℝ, (∀ i, L i → p i ≤ t) ∧ ∀ i, U i → t ≤ p i := by
  classical
  let l := Finset.univ.filter L
  let u := Finset.univ.filter U
  have hl (i) : i ∈ l ↔ L i := by simp [l]
  have hu (i) : i ∈ u ↔ U i := by simp [u]
  by_cases he : l.Nonempty
  · obtain ⟨i,hi,hm⟩ := l.exists_max_image p he
    exact ⟨p i,fun j hj => hm j ((hl j).mpr hj),fun j hj => h i j ((hl i).mp hi) hj⟩
  have hv (i) (hi : L i) : False := he ⟨i,(hl i).mpr hi⟩
  by_cases hf : u.Nonempty
  · obtain ⟨i,_,hm⟩ := u.exists_min_image p hf
    exact ⟨p i,fun j hj => (hv j hj).elim,fun j hj => hm j ((hu j).mpr hj)⟩
  exact ⟨0,fun j hj => (hv j hj).elim,fun j hj => (hf ⟨j,(hu j).mpr hj⟩).elim⟩

theorem scalar (A : ι → Prop) (a b : ι → ℝ) :
    (∃ t : ℝ, ∀ i, A i → t*a i+b i ≤ 0) ↔
      (∀ i, A i → a i = 0 → b i ≤ 0) ∧
      ∀ i j, A i → A j → a i < 0 → 0 < a j → a j*b i-a i*b j ≤ 0 := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨fun i hi he => by simpa only [he,mul_zero,zero_add] using h i hi,?_⟩
    intro i j hi hj hi' hj'
    linarith only [mul_nonpos_of_nonneg_of_nonpos hj'.le (h i hi),
      mul_nonneg_of_nonpos_of_nonpos hi'.le (h j hj)]
  rintro ⟨hz,hh⟩
  let p (i : ι) := -b i/a i
  obtain ⟨t,hl,hu⟩ := finite_interval (fun i => A i ∧ a i < 0) (fun j => A j ∧ 0 < a j) p
    (fun i j hi hj => by
      apply (div_le_iff_of_neg hi.2).mpr
      rw [div_mul_eq_mul_div,div_le_iff₀ hj.2]
      linarith only [hh i j hi.1 hj.1 hi.2 hj.2])
  refine ⟨t,fun i hi => ?_⟩
  rcases lt_trichotomy (a i) 0 with he|he|he
  · linarith only [(div_le_iff_of_neg he).mp (hl i ⟨hi,he⟩)]
  · simpa only [he,mul_zero,zero_add] using hz i hi he
  linarith only [(le_div_iff₀ he).mp (hu i ⟨hi,he⟩)]

end UniqueCFT.Rigidity.Velocity
end
