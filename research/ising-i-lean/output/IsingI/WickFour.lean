module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import IsingI.OrderedTests
import IsingI.Boundary
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The ordered Wick kernel and its action on products of four tests.
The same change of variables is used on a forward boundary ray and on
the Euclidean slice. -/

@[expose] public section
noncomputable section
namespace IsingI

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.Foundation.Tube
open QFTInfra.WickRotationReconstruction QFTInfra.WightmanAxiom QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter
open scoped Topology

namespace WickFour

/-- The projection to an ordered pair of insertions. -/
def pair {α : Type} (x : Fin 4 → α) (i j : Fin 4) : Fin 2 → α :=
  fun k => x (![i, j] k)

/-- Split a four-point integral along any prescribed permutation of labels. -/
theorem integral_pair_mul (σ : Equiv.Perm (Fin 4)) {A B : Config 2 2 → ℂ}
    (hA : Integrable A volume) (hB : Integrable B volume) :
    Integrable (fun x : Config 2 4 => A (pair x (σ 0) (σ 1)) * B (pair x (σ 2) (σ 3))) volume ∧
    (∫ x : Config 2 4, A (pair x (σ 0) (σ 1)) * B (pair x (σ 2) (σ 3))) =
      (∫ y, A y) * ∫ y, B y := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv.trans σ
  let T : Config 2 4 ≃ᵐ Config 2 2 × Config 2 2 :=
    (MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl (Point 2))).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ => Point 2))
  have hT : MeasurePreserving T volume volume :=
    (volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl (Point 2))
      (MeasurePreserving.id volume)).trans
      (volume_measurePreserving_sumPiEquivProdPi (fun _ => Point 2))
  have hT1 (x : Config 2 4) : pair x (σ 0) (σ 1) = (T x).1 := by
    funext k
    fin_cases k <;> rfl
  have hT2 (x : Config 2 4) : pair x (σ 2) (σ 3) = (T x).2 := by
    funext k
    fin_cases k <;> rfl
  simp_rw [hT1, hT2]
  have hAB : Integrable (fun y : Config 2 2 × Config 2 2 => A y.1 * B y.2) volume :=
    hA.mul_prod hB
  exact ⟨(hT.integrable_comp hAB.aestronglyMeasurable).mpr hAB,
    (hT.integral_comp' (fun y => A y.1 * B y.2)).trans (integral_prod_mul A B)⟩

/-- Each of the three ordered pairings factors after integration, including
the crossing pairing. The integrability assertion permits subtraction of
the disconnected part under the boundary integral. -/
theorem integral_wick (A : Fin 4 → Fin 4 → Config 2 2 → ℂ)
    (hA : ∀ i j, i < j → Integrable (A i j) volume) :
    Integrable (fun x : Config 2 4 => wickSum fun i j => A i j (pair x i j)) volume ∧
    (∫ x : Config 2 4, wickSum fun i j => A i j (pair x i j)) =
      wickSum fun i j => ∫ y, A i j y := by
  have h₁ := integral_pair_mul (Equiv.refl _) (hA 0 1 (by decide)) (hA 2 3 (by decide))
  have h₂ := integral_pair_mul (Equiv.swap 1 2) (hA 0 2 (by decide)) (hA 1 3 (by decide))
  have h₃ := integral_pair_mul ((Equiv.swap 1 2).trans (Equiv.swap 2 3))
    (hA 0 3 (by decide)) (hA 1 2 (by decide))
  simp (config := { decide := true }) [Equiv.swap_apply_def] at h₁ h₂ h₃
  refine ⟨(h₁.1.fun_add h₂.1).add h₃.1, ?_⟩
  unfold wickSum
  rw [integral_add (h₁.1.fun_add h₂.1) h₃.1, integral_add h₁.1 h₂.1, h₁.2, h₂.2, h₃.2]

/-- Absorb the product test into the individual factors before applying Fubini. -/
theorem integral_wick_mul (A : Fin 4 → Fin 4 → Config 2 2 → ℂ)
    (f : Fin 4 → Point 2 → ℂ)
    (hA : ∀ i j, i < j →
      Integrable (fun y => A i j y * (f i (y 0) * f j (y 1))) volume) :
    Integrable (fun x : Config 2 4 =>
      wickSum (fun i j => A i j (pair x i j)) * ∏ i, f i (x i)) volume ∧
    (∫ x : Config 2 4, wickSum (fun i j => A i j (pair x i j)) * ∏ i, f i (x i)) =
      wickSum fun i j => ∫ y, A i j y * (f i (y 0) * f j (y 1)) := by
  let B := fun i j y => A i j y * (f i (y 0) * f j (y 1))
  have h (x : Config 2 4) :
      wickSum (fun i j => A i j (pair x i j)) * ∏ i, f i (x i) =
        wickSum fun i j => B i j (pair x i j) := by
    simp only [wickSum, B, pair, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_four]
    ring
  simp_rw [h]
  exact integral_wick B hA

private theorem future_iff (x : Point 2) :
    x ∈ openFutureCone 2 ↔ 0 < x 0 ∧ x 1 ^ 2 + x 2 ^ 2 < x 0 ^ 2 := by
  simp [openFutureCone, square, metric, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.diagonal_apply]
  intro _
  constructor <;> intro h <;> nlinarith

/-- The open future cone is closed under addition. -/
theorem future_add {x y : Point 2} (hx : x ∈ openFutureCone 2)
    (hy : y ∈ openFutureCone 2) : x + y ∈ openFutureCone 2 := by
  obtain ⟨hx₀, hx⟩ := (future_iff x).mp hx
  obtain ⟨hy₀, hy⟩ := (future_iff y).mp hy
  have h : x 1 * y 1 + x 2 * y 2 < x 0 * y 0 := by
    have h' : 0 < (x 0 * y 0) * (x 0 * y 0 - (x 1 * y 1 + x 2 * y 2)) := by
      nlinarith only [mul_lt_mul_of_pos_right hx (sq_pos_of_pos hy₀),
        mul_lt_mul_of_pos_right hy (sq_pos_of_pos hx₀),
        sq_nonneg (x 1 * y 0 - x 0 * y 1), sq_nonneg (x 2 * y 0 - x 0 * y 2)]
    exact sub_pos.mp (pos_of_mul_pos_right h' (mul_pos hx₀ hy₀).le)
  apply (future_iff _).mpr
  simp only [Pi.add_apply]
  exact ⟨add_pos hx₀ hy₀, by nlinarith only [hx, hy, h]⟩

/-- The first point and all subsequent increments of a retained ordered
pair are sums of consecutive increments of the original configuration. -/
theorem forward_pair {η : Config 2 4} (hη : ForwardDirection η) {i j : Fin 4}
    (hij : i < j) : ForwardDirection (pair η i j) := by
  have h₀ : η 0 ∈ openFutureCone 2 := by simpa using hη 0
  have h₀₁ : η 1 - η 0 ∈ openFutureCone 2 := hη 1
  have h₁₂ : η 2 - η 1 ∈ openFutureCone 2 := hη 2
  have h₂₃ : η 3 - η 2 ∈ openFutureCone 2 := hη 3
  have h₁ : η 1 ∈ openFutureCone 2 := by simpa using future_add h₀₁ h₀
  have h₂ : η 2 ∈ openFutureCone 2 := by simpa using future_add h₁₂ h₁
  have h₃ : η 3 ∈ openFutureCone 2 := by simpa using future_add h₂₃ h₂
  have h₀₂ : η 2 - η 0 ∈ openFutureCone 2 := by
    simpa using future_add h₁₂ h₀₁
  have h₁₃ : η 3 - η 1 ∈ openFutureCone 2 := by
    simpa using future_add h₂₃ h₁₂
  have h₀₃ : η 3 - η 0 ∈ openFutureCone 2 := by
    simpa using future_add h₂₃ h₀₂
  intro k
  fin_cases k
  · change η i - 0 ∈ openFutureCone 2
    rw [sub_zero]
    fin_cases i <;> assumption
  · change η j - η i ∈ openFutureCone 2
    fin_cases i <;> fin_cases j <;> first | assumption | exact absurd hij (by decide)

/-- The kernel of the centered truncated four-point function. -/
def truncated (F : ComplexConfig 2 4 → ℂ) (G : ComplexConfig 2 2 → ℂ)
    (z : ComplexConfig 2 4) : ℂ :=
  F z - wickSum fun i j => G (pair z i j)

theorem differentiableOn_truncated {F : ComplexConfig 2 4 → ℂ} {G : ComplexConfig 2 2 → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 4))
    (hG : DifferentiableOn ℂ G (forwardTube 2 2)) :
    DifferentiableOn ℂ (truncated F G) (forwardTube 2 4) := by
  have h (i j : Fin 4) (hij : i < j) :
      DifferentiableOn ℂ (fun z => G (pair z i j)) (forwardTube 2 4) := by
    have hp : Differentiable ℂ (fun z : ComplexConfig 2 4 => pair z i j) :=
      differentiable_pi.mpr fun k => differentiable_apply (![i, j] k)
    exact hG.comp hp.differentiableOn (fun z hz =>
      forward_pair (η := fun i μ => (z i μ).im) hz hij)
  exact hF.sub ((((h 0 1 (by decide)).mul (h 2 3 (by decide))).add
    ((h 0 2 (by decide)).mul (h 1 3 (by decide)))).add
    ((h 0 3 (by decide)).mul (h 1 2 (by decide))))

/-- On ordered compact supports, the moment representation and Wick
pairing give the same absolutely integrable product. -/
theorem moment_wick_integral {n : ℕ} {μ : FieldLaw}
    {E : OS 2 E2.InteriorPositiveTime E4.Schwartz}
    (hr : IsSchwingerFamilyOf μ E)
    {G : ComplexConfig 2 n → ℂ} (hG : DifferentiableOn ℂ G (forwardTube 2 n))
    (hs : ∀ F : ZeroTest 2 n, E.S n F = ∫ x, G (wickRotate x) * F.val x)
    (f : Fin n → RealTest)
    (hc : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hp : ∀ i x, x ∈ tsupport (f i : Point 2 → ℝ) → 0 < x 0)
    (ho : ∀ i j, i < j → ∀ x y, x ∈ tsupport (f i : Point 2 → ℝ) →
      y ∈ tsupport (f j : Point 2 → ℝ) → x 0 < y 0) :
    Integrable (fun x => G (wickRotate x) * ∏ i, (f i (x i) : ℂ)) volume ∧
    (mixedMoment μ f : ℂ) = (∫ x, G (wickRotate x) * ∏ i, (f i (x i) : ℂ)) ∧
    ∀ x : Config 2 n, (∏ i, (f i (x i) : ℂ)) ≠ 0 → wickRotate x ∈ forwardTube 2 n := by
  obtain ⟨M, hM, _, he, _⟩ := hr
  obtain ⟨F, hF, hμ⟩ := (hM n f).2
  obtain ⟨hv, hcomp, hw⟩ := ordered_tensor f hc hp ho F hF
  have hF' (x : Config 2 n) : F x = ∏ i, (f i (x i) : ℂ) := by
    rw [hF, Complex.ofReal_prod]
  simp_rw [← hF']
  refine ⟨?_, ?_, fun x hx => hw x (subset_tsupport _ hx)⟩
  · have hrot : Continuous (wickRotate (d := 2) (n := n)) := by
      refine continuous_pi fun i => continuous_pi fun k => ?_
      by_cases hk : k = 0 <;> simp only [wickRotate, hk, ↓reduceIte] <;> fun_prop
    have h : ContinuousOn (fun x => G (wickRotate x)) (tsupport (F : Config 2 n → ℂ)) :=
      hG.continuousOn.comp hrot.continuousOn hw
    have hi := (h.mul F.continuous.continuousOn).integrableOn_compact (μ := volume) hcomp
    refine hi.integrable_of_forall_notMem_eq_zero ?_
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  · exact hμ.symm.trans ((he n ⟨F, hv⟩).symm.trans (hs ⟨F, hv⟩))

/-- The fourth cumulant on any ordered product of compact real tests is
the Euclidean integral of the truncated kernel against that product. -/
theorem cumulant_wick_integral {μ : FieldLaw} {E : OS 2 E2.InteriorPositiveTime E4.Schwartz}
    (hr : IsSchwingerFamilyOf μ E)
    {F : ComplexConfig 2 4 → ℂ} {G : ComplexConfig 2 2 → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 4))
    (hG : DifferentiableOn ℂ G (forwardTube 2 2))
    (hsF : ∀ H : ZeroTest 2 4, E.S 4 H = ∫ x, F (wickRotate x) * H.val x)
    (hsG : ∀ H : ZeroTest 2 2, E.S 2 H = ∫ x, G (wickRotate x) * H.val x)
    (f : Fin 4 → RealTest)
    (hc : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hp : ∀ i x, x ∈ tsupport (f i : Point 2 → ℝ) → 0 < x 0)
    (ho : ∀ i j, i < j → ∀ x y, x ∈ tsupport (f i : Point 2 → ℝ) →
      y ∈ tsupport (f j : Point 2 → ℝ) → x 0 < y 0) :
    (centeredFourthCumulant μ.toMeasure (fun i ξ => ξ (f i)) : ℂ) =
      (∫ x, truncated F G (wickRotate x) * ∏ i, (f i (x i) : ℂ)) ∧
    ∀ x : Config 2 4, (∏ i, (f i (x i) : ℂ)) ≠ 0 → wickRotate x ∈ forwardTube 2 4 := by
  have hm := moment_wick_integral hr hF hsF f hc hp ho
  have h₂ (i j : Fin 4) (hij : i < j) :
      Integrable (fun y => G (wickRotate y) * ((f i (y 0) : ℂ) * (f j (y 1) : ℂ))) volume ∧
      ((∫ ξ : TemperedField, ξ (f i) * ξ (f j) ∂μ.toMeasure : ℝ) : ℂ) =
        ∫ y, G (wickRotate y) * ((f i (y 0) : ℂ) * (f j (y 1) : ℂ)) := by
    have hord (a b : Fin 2) (hab : a < b) : ![i, j] a < ![i, j] b := by
      fin_cases a <;> fin_cases b <;> first | exact hij | exact absurd hab (by decide)
    have h := moment_wick_integral hr hG hsG (pair f i j) (fun a => hc _)
      (fun a => hp _) (fun a b hab => ho _ _ (hord a b hab))
    simpa only [mixedMoment, Fin.prod_univ_two, pair, Matrix.cons_val_zero,
      Matrix.cons_val_one] using And.intro h.1 h.2.1
  have hwick := integral_wick_mul (fun _ _ y => G (wickRotate y))
    (fun i y => (f i y : ℂ)) (fun i j hij => (h₂ i j hij).1)
  refine ⟨?_, hm.2.2⟩
  have hsplit (x : Config 2 4) :
      truncated F G (wickRotate x) * ∏ i, (f i (x i) : ℂ) =
        F (wickRotate x) * ∏ i, (f i (x i) : ℂ) -
        wickSum (fun i j => G (wickRotate (pair x i j))) * ∏ i, (f i (x i) : ℂ) := by
    rw [truncated, sub_mul]
    rfl
  simp_rw [hsplit]
  rw [integral_sub hm.1 hwick.1, hwick.2, ← hm.2.1]
  simp only [centeredFourthCumulant, mixedMoment, wickSum, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul, (h₂ 0 1 (by decide)).2, (h₂ 2 3 (by decide)).2,
    (h₂ 0 2 (by decide)).2, (h₂ 1 3 (by decide)).2, (h₂ 0 3 (by decide)).2,
    (h₂ 1 2 (by decide)).2]

/-- The negative fourth cumulant is detected by four separated bumps.
Hence the truncated kernel cannot vanish on the tube. -/
theorem exists_ne_zero {μ : FieldLaw} {E : OS 2 E2.InteriorPositiveTime E4.Schwartz}
    (hr : IsSchwingerFamilyOf μ E) (h₄ : HasNegativeFourthCumulants μ)
    {F : ComplexConfig 2 4 → ℂ} {G : ComplexConfig 2 2 → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 4))
    (hG : DifferentiableOn ℂ G (forwardTube 2 2))
    (hsF : ∀ H : ZeroTest 2 4, E.S 4 H = ∫ x, F (wickRotate x) * H.val x)
    (hsG : ∀ H : ZeroTest 2 2, E.S 2 H = ∫ x, G (wickRotate x) * H.val x) :
    ∃ z ∈ forwardTube 2 4, truncated F G z ≠ 0 := by
  obtain ⟨f, hf, hc, hp, ho⟩ := exists_ordered_tests
  obtain ⟨he, ht⟩ := cumulant_wick_integral hr hF hG hsF hsG f hc hp ho
  by_contra! hzero
  have h (x : Config 2 4) :
      truncated F G (wickRotate x) * ∏ i, (f i (x i) : ℂ) = 0 := by
    by_cases hx : (∏ i, (f i (x i) : ℂ)) = 0
    · exact mul_eq_zero_of_right _ hx
    · exact mul_eq_zero_of_left (hzero _ (ht x hx)) _
  simp only [h, integral_zero, Complex.ofReal_eq_zero] at he
  exact (h₄ f hf).ne he

/-- Boundary pairing on a four-fold product. The limit of each term uses
only the two-point boundary value in its own retained direction. -/
theorem tendsto_truncated {F : ComplexConfig 2 4 → ℂ} {G : ComplexConfig 2 2 → ℂ}
    {W : NPointFamily 2}
    (hF : DifferentiableOn ℂ F (forwardTube 2 4))
    (hG : DifferentiableOn ℂ G (forwardTube 2 2))
    (hbF : HasBoundaryValue F (W 4)) (hbG : HasBoundaryValue G (W 2))
    (f : Fin 4 → SchwartzMap (Point 2) ℂ) (H : Test 2 4)
    (P : Fin 4 → Fin 4 → Test 2 2)
    (hH : ∀ x, H x = ∏ i, f i (x i))
    (hP : ∀ i j x, P i j x = f i (x 0) * f j (x 1))
    (hcH : HasCompactSupport (H : Config 2 4 → ℂ))
    (hcP : ∀ i j, HasCompactSupport (P i j : Config 2 2 → ℂ))
    (η : Config 2 4) (hη : ForwardDirection η) :
    Tendsto (fun ε : ℝ => ∫ x : Config 2 4, truncated F G (approach x η ε) * ∏ i, f i (x i))
      (𝓝[>] 0) (𝓝 (W 4 H - wickSum (fun i j => W 2 (P i j)))) := by
  let A := fun (ε : ℝ) (i j : Fin 4) (y : Config 2 2) => G (approach y (pair η i j) ε)
  have h₄ := hbF H η hη
  simp_rw [hH] at h₄
  have h₂ (i j : Fin 4) (hij : i < j) :
      Tendsto (fun ε => ∫ y, A ε i j y * (f i (y 0) * f j (y 1)))
        (𝓝[>] 0) (𝓝 (W 2 (P i j))) := by
    have h := hbG (P i j) _ (forward_pair hη hij)
    simp_rw [hP] at h
    exact h
  have hw : Tendsto (fun ε => wickSum fun i j => ∫ y, A ε i j y * (f i (y 0) * f j (y 1)))
      (𝓝[>] 0) (𝓝 (wickSum fun i j => W 2 (P i j))) :=
    (((h₂ 0 1 (by decide)).mul (h₂ 2 3 (by decide))).add
      ((h₂ 0 2 (by decide)).mul (h₂ 1 3 (by decide)))).add
      ((h₂ 0 3 (by decide)).mul (h₂ 1 2 (by decide)))
  refine (h₄.sub hw).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hFi := integrable_approach_compact hF hη hε hcH
  simp_rw [hH] at hFi
  have hGi (i j : Fin 4) (hij : i < j) :
      Integrable (fun y => A ε i j y * (f i (y 0) * f j (y 1))) volume := by
    have h := integrable_approach_compact hG (forward_pair hη hij) hε (hcP i j)
    simp_rw [hP] at h
    exact h
  have hI := integral_wick_mul (A ε) (fun i => f i) hGi
  rw [← hI.2, ← integral_sub hFi hI.1]
  simp only [truncated, sub_mul]
  rfl

/-- Wick factorization would give the truncated kernel zero boundary
value on all compact products of one-point tests. -/
theorem tendsto_zero_of_factorization {F : ComplexConfig 2 4 → ℂ} {G : ComplexConfig 2 2 → ℂ}
    {W : NPointFamily 2}
    (hF : DifferentiableOn ℂ F (forwardTube 2 4))
    (hG : DifferentiableOn ℂ G (forwardTube 2 2))
    (hbF : HasBoundaryValue F (W 4)) (hbG : HasBoundaryValue G (W 2))
    (h : ¬HasNonzeroTruncatedFourPoint W)
    (f : Fin 4 → SchwartzMap (Point 2) ℂ) (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℂ))
    (η : Config 2 4) (hη : ForwardDirection η) :
    Tendsto (fun ε : ℝ => ∫ x : Config 2 4, truncated F G (approach x η ε) * ∏ i, f i (x i))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨H, hH, hcH⟩ := exists_compact_tensor f hf
  choose P hp hcP using fun i j : Fin 4 =>
    exists_compact_tensor (pair f i j) (fun k => hf _)
  have hP (i j : Fin 4) (x : Config 2 2) : P i j x = f i (x 0) * f j (x 1) := by
    rw [hp, Fin.prod_univ_two]
    rfl
  have he : W 4 H = wickSum (fun i j => W 2 (P i j)) := by
    by_contra hne
    exact h ⟨f, H, P, hH, hP, hne⟩
  have ht := tendsto_truncated hF hG hbF hbG f H P hH hP hcH hcP η hη
  rwa [he, sub_self] at ht

end WickFour

/-- A Wick partner of the Schwinger family inherits a nonzero truncated
four-point distribution from strict negativity of the Euclidean cumulant. -/
theorem wick_four_nonzero (μ : FieldLaw) (E : OS 2 E2.InteriorPositiveTime E4.Schwartz)
    (hr : IsSchwingerFamilyOf μ E) (h₄ : HasNegativeFourthCumulants μ)
    (R : WightmanFamily 2) (hw : IsWickPair E.S R.W) :
    HasNonzeroTruncatedFourPoint R.W := by
  obtain ⟨F, hF, hbF, hsF⟩ := hw 4
  obtain ⟨G, hG, hbG, hsG⟩ := hw 2
  obtain ⟨z, hz, hne⟩ := WickFour.exists_ne_zero hr h₄ hF hG hsF hsG
  by_contra h
  exact hne (eq_zero_of_boundary_prod_zero (WickFour.differentiableOn_truncated hF hG)
    (WickFour.tendsto_zero_of_factorization hF hG hbF hbG h) z hz)

end IsingI
end
