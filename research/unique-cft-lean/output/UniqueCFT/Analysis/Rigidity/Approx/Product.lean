module

public import UniqueCFT.Analysis.Rigidity.Approx.Convolution

/-! Closure under the ring operations and the polynomial inputs
needed for a finite system of equations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ : Type} {f g : MvPowerSeries σ ℂ}

theorem Bound.constant (z : ℂ) (w : (σ →₀ ℕ) →+ ℕ) (r : ℝ) :
    Bound (MvPowerSeries.C z) w r ‖z‖ := by
  classical
  intro t
  by_cases hz : 0 ∈ t
  · rw [Finset.sum_eq_single_of_mem 0 hz]
    · simp [coeff_zero_C]
    intro d _ hd
    simp [coeff_C_of_ne_zero hd]
  rw [Finset.sum_eq_zero]
  · exact norm_nonneg z
  intro d hd
  simp [coeff_C_of_ne_zero (show d ≠ 0 from fun e => hz (e ▸ hd))]

theorem Bound.one (w : (σ →₀ ℕ) →+ ℕ) (r : ℝ) : Bound 1 w r 1 := by
  simpa using Bound.constant (1 : ℂ) w r

theorem Conv.C (z : ℂ) : Conv (MvPowerSeries.C z : MvPowerSeries σ ℂ) :=
  ⟨1,one_pos,‖z‖,Bound.constant _ _ _⟩

theorem Conv.zero : Conv (0 : MvPowerSeries σ ℂ) := by simpa using Conv.C (σ := σ) 0

theorem Conv.one : Conv (1 : MvPowerSeries σ ℂ) := by simpa using Conv.C (σ := σ) 1

theorem Conv.monomial (d : σ →₀ ℕ) (a : ℂ) : Conv (MvPowerSeries.monomial d a) := by
  classical
  refine ⟨1,one_pos,‖a‖,fun t => ?_⟩
  by_cases hd : d ∈ t
  · rw [Finset.sum_eq_single_of_mem d hd]
    · simp [coeff_monomial_same]
    intro i _ hi
    simp [coeff_monomial_ne hi]
  rw [Finset.sum_eq_zero]
  · exact norm_nonneg a
  intro i hi
  simp [coeff_monomial_ne (show i ≠ d from fun e => hd (e ▸ hi))]

theorem Conv.X (i : σ) : Conv (MvPowerSeries.X i : MvPowerSeries σ ℂ) :=
  Conv.monomial (Finsupp.single i 1) 1

theorem Conv.mul (h : Conv f) (k : Conv g) : Conv (f*g) := by
  obtain ⟨r,hr,A,h⟩ := h
  obtain ⟨s,hs,B,k⟩ := k
  have hc := lt_min hr hs
  exact ⟨min r s,hc,A*B,(h.mono hc.le (min_le_left _ _)).mul
    (k.mono hc.le (min_le_right _ _)) hc.le⟩

theorem Conv.sub (h : Conv f) (k : Conv g) : Conv (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

def convergent (σ : Type) : Subalgebra ℂ (MvPowerSeries σ ℂ) where
  carrier := {f | Conv f}
  mul_mem' := Conv.mul
  add_mem' := Conv.add
  algebraMap_mem' := Conv.C

@[simp] theorem mem_convergent : f ∈ convergent σ ↔ Conv f := Iff.rfl

theorem Conv.pow (h : Conv f) (n : ℕ) : Conv (f^n) :=
  (convergent σ).pow_mem h n

theorem Conv.sum {ι : Type*} (s : Finset ι) {u : ι → MvPowerSeries σ ℂ}
    (h : ∀ i ∈ s, Conv (u i)) : Conv (∑ i ∈ s, u i) :=
  (convergent σ).sum_mem h

theorem Conv.prod {ι : Type*} (s : Finset ι) {u : ι → MvPowerSeries σ ℂ}
    (h : ∀ i ∈ s, Conv (u i)) : Conv (∏ i ∈ s, u i) :=
  (convergent σ).prod_mem h

end UniqueCFT.Rigidity.Approx
end
