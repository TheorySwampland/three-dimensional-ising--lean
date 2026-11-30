module

public import NonzeroQFT.MirrorField

/-! Positivity of finite reflected Gram forms of polynomial observables. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory

/-- A finite real linear combination of half-space polynomial observables has a real
nonnegative reflected Gram form. The real coefficients combine the observables indexed
by `r` and the complex coefficients combine the monomials in each observable. -/
theorem HasPolynomialMirrorPositivity.gram (m : FieldMirror) {μ : FieldLaw}
    (hRP : HasPolynomialMirrorPositivity μ m.level m.reflect)
    (hInt : ∀ (l : ℕ) (f : Fin l → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure)
    {ι : Type*} [Fintype ι] {k : ℕ} {n : Fin k → ℕ}
    (c : Fin k → ℂ) (d : ι → ℝ) (F : ι → (i : Fin k) → Fin (n i) → RealTest)
    (hF : ∀ r i j x, m.level x ≤ 0 → F r i j x = 0) :
    let q := ∑ r, ∑ s, (d r : ℂ) * (d s : ℂ) *
      ∑ i, ∑ j, (star (c i) * c j) *
        (mixedMoment μ (Fin.append (fun l => m.reflectTest (F r i l)) (F s j)) : ℂ)
    q.im = 0 ∧ 0 ≤ q.re := by
  let e : Fin (Fintype.card (ι × Fin k)) ≃ ι × Fin k := (Fintype.equivFin _).symm
  let cf (x : ι × Fin k) : ℂ := (d x.1 : ℂ) * c x.2
  let ff (x : ι × Fin k) : Fin (n x.2) → RealTest := F x.1 x.2
  let gg (x : ι × Fin k) : Fin (n x.2) → RealTest := fun j => m.reflectTest (ff x j)
  let term (x y : ι × Fin k) : ℂ :=
    (star (cf x) * cf y) * (mixedMoment μ (Fin.append (gg x) (ff y)) : ℂ)
  let pair := mirrorPolynomialPair μ (fun a => cf (e a)) (fun a => ff (e a)) (fun a => gg (e a))
  have h : pair.im = 0 ∧ 0 ≤ pair.re :=
    hRP.reflected m (fun a => cf (e a)) (fun a => ff (e a))
      (fun a j x hx => hF (e a).1 (e a).2 j x hx)
  have hpair :
      pair = ∑ r, ∑ s, (d r : ℂ) * (d s : ℂ) *
        ∑ i, ∑ j, (star (c i) * c j) *
          (mixedMoment μ (Fin.append (fun l => m.reflectTest (F r i l)) (F s j)) : ℂ) := by
    calc
      _ = ∑ a, ∑ b, term (e a) (e b) := mirrorPolynomialPair_eq_sum μ hInt _ _ _
      _ = ∑ x, ∑ y, term x y := by
        simp_rw [e.sum_comp]
        exact e.sum_comp (fun x => ∑ y, term x y)
      _ = _ := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [term, cf, ff, gg, star_mul, Complex.star_def, Complex.conj_ofReal]
        ring
  rw [hpair] at h
  exact h

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
