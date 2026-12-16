module

public import UniqueCFT.Analysis.Rigidity.Approx.PolyFamily
public import UniqueCFT.Analysis.Rigidity.Approx.Regularity

/-! Prepare a convergent approximate root with a common divisor.
The extra equation keeps the Jacobian product associated to this
divisor. Matching the first nonvanishing axial coefficient separately
ensures that the divisor itself survives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries IsLocalRing

variable {σ δ ι : Type} [Finite σ] [Finite δ] [Finite ι]
    {A : Polynomial (MvPowerSeries σ ℂ)} {W : δ → MvPowerSeries (Option σ) ℂ}
    {g : ι → MvPowerSeries δ ℂ} {h : MvPowerSeries δ ℂ}

theorem divisible_approximation (ih : Approximation σ) (hA : A.IsDistinguishedAt (maximalIdeal _))
    (hp : 0 < A.natDegree) (hW : ∀ k, constantCoeff (W k) = 0)
    (hg : ∀ i, Conv (g i)) (hh : Conv h) (hr : ∀ i, subst W (g i) = 0)
    (hu : Associated (X none * subst W h) (fromPoly A)) (N L : ℕ) :
    ∃ a : MvPowerSeries (Option σ) ℂ, ∃ p : δ → MvPowerSeries (Option σ) ℂ,
      Conv a ∧ a ≠ 0 ∧ (∀ k, Conv (p k)) ∧ constantCoeff a = 0 ∧ (∀ k, constantCoeff (p k) = 0) ∧
      Same N a (fromPoly A) ∧ (∀ k, Same N (p k) (W k)) ∧
      (∀ i, a^L ∣ subst p (g i)) ∧ Associated (X none * subst p h) a := by
  let G : Option ι → MvPowerSeries δ ℂ := fun i => i.elim h g
  let e : Option ι → ℕ := fun i => i.elim 1 fun _ => L
  let t : Option ι → ℕ := fun i => i.elim 1 fun _ => 0
  have hG : ∀ i, Conv (G i) := by
    rintro (_|i)
    · exact hh
    exact hg i
  have hd : ∀ i, (fromPoly A)^(e i) ∣ (X none)^(t i) * subst W (G i) := by
    rintro (_|i)
    · change (fromPoly A)^1 ∣ (X none)^1 * subst W h
      rw [pow_one,pow_one]
      exact hu.dvd'
    change (fromPoly A)^L ∣ (X none)^0 * subst W (g i)
    rw [hr i,mul_zero]
    exact dvd_zero _
  obtain ⟨a,p,hc,hpc,ha,hz,hs,ht,hri⟩ := poly_family ih hA hp hW G e t hG hd
    (max N (A.natDegree+1))
  obtain ⟨h₁,h₂⟩ := fromPoly_regular hA rfl
  have h₃ := hs.mono (le_max_right _ _)
  have h₄ : a ≠ 0 := h₃.ne (by rw [Finsupp.degree_single]; exact Nat.lt_succ_self _) h₁
  refine ⟨a,p,hc,h₄,hpc,ha,hz,hs.mono (le_max_left _ _),
    fun k => (ht k).mono (le_max_left _ _),?_,?_⟩
  · intro i
    have hh' := hri (some i)
    change a^L ∣ (X none)^0 * subst p (g i) at hh'
    rwa [pow_zero,one_mul] at hh'
  have he := hri none
  change a^1 ∣ (X none)^1 * subst p h at he
  rw [pow_one,pow_one] at he
  exact dvd_unit_of_same h₁ h₂ h₃ ((Same.refl _ _).mul
    ((Same.subst h hz hW ht).mono (le_max_right _ _))) hu he

end UniqueCFT.Rigidity.Approx
end
