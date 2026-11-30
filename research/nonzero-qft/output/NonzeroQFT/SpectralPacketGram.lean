module

public import NonzeroQFT.HankelPositive
public import NonzeroQFT.HankelMirrorVolume

/-! Finite complex Gram forms of reflected polynomial packets at arbitrary spatial offsets. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom

/-- Collect a finite linear combination of polynomial packets into a single polynomial.
Complex amplitudes are conjugated only on the left. -/
theorem mirrorPolynomialPair_combine (μ : FieldLaw)
    (hI : ∀ (l : ℕ) (f : Fin l → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure)
    {ι : Type*} [Fintype ι] {k : ℕ} {n : Fin k → ℕ}
    (c : Fin k → ℂ) (d : ι → ℂ) (F G : ι → (i : Fin k) → Fin (n i) → RealTest)
    (e : Fin (Fintype.card (ι × Fin k)) ≃ ι × Fin k) :
    mirrorPolynomialPair μ (fun a => d (e a).1 * c (e a).2)
      (fun a => F (e a).1 (e a).2) (fun a => G (e a).1 (e a).2) =
      ∑ r, ∑ s, star (d r) * d s * mirrorPolynomialPair μ c (F s) (G r) := by
  let term (x y : ι × Fin k) := star (d x.1 * c x.2) * (d y.1 * c y.2) *
    (mixedMoment μ (Fin.append (G x.1 x.2) (F y.1 y.2)) : ℂ)
  calc
    _ = ∑ a, ∑ b, term (e a) (e b) := mirrorPolynomialPair_eq_sum μ hI _ _ _
    _ = ∑ x, ∑ y, term x y := by
      simp_rw [e.sum_comp]
      exact e.sum_comp (fun x => ∑ y, term x y)
    _ = _ := by
      simp only [Fintype.sum_prod_type, mirrorPolynomialPair_eq_sum μ hI]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [term, star_mul]
      ring

/-- Translating the two clusters independently leaves only their separation in an
ordinary stationary pairing. The left cluster's translation is reflected. -/
theorem mirrorPolynomialPair_reflect_offsets {μ : FieldLaw} (m : FieldMirror)
    (hT : TranslationInvariantMoments μ)
    (hI : ∀ (l : ℕ) (f : Fin l → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (F G : (i : Fin k) → Fin (n i) → RealTest) (u w : Point 2) :
    mirrorPolynomialPair μ c (fun i j => shiftProbe w (F i j))
      (fun i j => m.reflectTest (shiftProbe u (G i j))) =
    mirrorPolynomialPair μ c (fun i j => shiftProbe (w - m.reflect u) (F i j))
      (fun i j => m.reflectTest (G i j)) := by
  simp only [mirrorPolynomialPair_eq_sum μ hI]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 2
  let f := Fin.append (fun l => m.reflectTest (shiftProbe u (G i l)))
    (fun l => shiftProbe w (F j l))
  refine (hT _ f (-m.reflect u)).symm.trans ?_
  congr 1
  funext l
  refine Fin.addCases (fun a => ?_) (fun b => ?_) l
  · apply SchwartzMap.ext
    intro x
    simp only [f, Fin.append_left, shiftProbe_apply, FieldMirror.reflectTest_apply,
      sub_neg_eq_add, map_add, m.reflect_involutive u, add_sub_cancel_right]
  · apply SchwartzMap.ext
    intro x
    simp only [f, Fin.append_right, shiftProbe_apply]
    congr 1
    abel

/-- The scalar quadratic forms of the spatially sampled reflected matrix are real
and nonnegative. The displacement on the ordinary correlation is the right offset
minus the reflected left offset. -/
theorem spatial_polynomialPacket_gram {μ : FieldLaw} (m : FieldMirror)
    (hT : TranslationInvariantMoments μ)
    (hRP : HasPolynomialMirrorPositivity μ m.level m.reflect)
    (hI : ∀ (l : ℕ) (f : Fin l → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure)
    {ι : Type*} [Fintype ι] {k : ℕ} {n : Fin k → ℕ}
    (c : Fin k → ℂ) (d : ι → ℂ) (F : ι → (i : Fin k) → Fin (n i) → RealTest)
    (u : ι → Point 2) (hF : ∀ r i j x, m.level x ≤ 0 → shiftProbe (u r) (F r i j) x = 0) :
    let Q := ∑ r, ∑ s, star (d r) * d s *
      mirrorPolynomialPair μ c (fun i j => shiftProbe (u s - m.reflect (u r)) (F s i j))
        (fun i j => m.reflectTest (F r i j))
    Q.im = 0 ∧ 0 ≤ Q.re := by
  let e := (Fintype.equivFin (ι × Fin k)).symm
  let f (r : ι) (i : Fin k) (j : Fin (n i)) := shiftProbe (u r) (F r i j)
  have h := hRP.reflected m (fun a => d (e a).1 * c (e a).2)
    (fun a => f (e a).1 (e a).2) (fun a j x hx => hF (e a).1 (e a).2 j x hx)
  have heq := mirrorPolynomialPair_combine μ hI c d f
    (fun r i j => m.reflectTest (f r i j)) e
  dsimp only at h ⊢
  rw [heq] at h
  simpa only [f, mirrorPolynomialPair_reflect_offsets m hT hI] using h

/-- For transverse offsets, reflection turns the difference of normal coordinates
into their sum and preserves the difference of transverse positions. -/
theorem FieldMirror.delayed_displacement (m : FieldMirror) {v : Point 2}
    (hv : m.reflect v = -v) (A s t : ℝ) (y z : Point 2) (hy : m.reflect y = y) :
    ((A / 2 + t) • v + z) - m.reflect ((A / 2 + s) • v + y) =
      (A + s + t) • v + (z - y) := by
  rw [map_add, map_smul, hv, hy, smul_neg]
  have heq : A + s + t = (A / 2 + t) + (A / 2 + s) := by ring
  rw [heq, add_smul (A / 2 + t) (A / 2 + s)]
  abel

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
