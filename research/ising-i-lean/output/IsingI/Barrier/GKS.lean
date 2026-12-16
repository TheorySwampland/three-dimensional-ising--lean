module

public import IsingI.Barrier.Basic
import IsingI.Barrier.Tangent
import NonzeroQFT.TorusBoundaryComparisonSpin
import NonzeroQFT.GriffithsRestriction

/-! Ferromagnetic comparison for the directed pair array, with the
external field treated as a family of one-spin interactions. -/

@[expose] public section
noncomputable section
namespace IsingI.Barrier

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {V : Type*} [Fintype V]

private def exponents : (V × V) ⊕ V → V → ℕ
  | .inl (i, j) => Pi.single i 1 + Pi.single j 1
  | .inr i => Pi.single i 1

private def interaction (J : V → V → ℝ) (h : V → ℝ) : (V × V) ⊕ V → ℝ
  | .inl (i, j) => J i j
  | .inr i => h i

private theorem monomial_one (i : V) (σ : V → Bool) :
    FiniteSpin.monomial (Pi.single i 1) σ = sgn (σ i) := by
  rw [FiniteSpin.monomial, Finset.prod_eq_single i]
  · simp [FiniteSpin.sign, sgn]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem mass_eq_boltzmann (J : V → V → ℝ) (h : V → ℝ) (σ : V → Bool) :
    mass J h σ = FiniteSpin.boltzmann Finset.univ exponents (interaction J h) σ := by
  simp only [mass, hamiltonian, FiniteSpin.boltzmann, Fintype.sum_sum_type,
    Fintype.sum_prod_type, interaction, exponents, FiniteSpin.monomial_add, monomial_one,
    mul_assoc]

private theorem mean_eq_expectation (J : V → V → ℝ) (h : V → ℝ) (i : V) :
    mean J h i =
      FiniteSpin.expectation Finset.univ exponents (interaction J h) (Pi.single i 1) := by
  simp only [mean, average, part, mass_eq_boltzmann, FiniteSpin.expectation, FiniteSpin.numerator,
    monomial_one, FiniteSpin.monomial_zero, mul_one]

/-- Comparison allows signed interactions on the smaller side when
their absolute values are dominated by the larger ferromagnet. -/
theorem abs_mean_le {K J : V → V → ℝ} {g h : V → ℝ}
    (hKJ : ∀ i j, |K i j| ≤ J i j) (hgh : ∀ i, |g i| ≤ h i) (i : V) :
    |mean K g i| ≤ mean J h i := by
  rw [mean_eq_expectation, mean_eq_expectation]
  apply FiniteSpin.abs_expectation_le_of_abs_coupling_le
  rintro (⟨j, k⟩ | j) _
  · exact hKJ j k
  · exact hgh j

/-- Griffiths monotonicity of the magnetization in every directed coupling. -/
theorem mean_mono_coupling {K J : V → V → ℝ} {h : V → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hKJ : K ≤ J) (hh : 0 ≤ h) (i : V) :
    mean K h i ≤ mean J h i := by
  refine (le_abs_self _).trans (abs_mean_le (fun x y => ?_) (fun x => ?_) i)
  · rw [abs_of_nonneg (hK x y)]
    exact hKJ x y
  · exact (abs_of_nonneg (hh x)).le

private theorem correlation_eq_expectation (J : V → V → ℝ) (h : V → ℝ) (i j : V) :
    correlation J h i j = FiniteSpin.expectation Finset.univ exponents (interaction J h)
      (Pi.single i 1 + Pi.single j 1) := by
  simp only [correlation, average, part, mass_eq_boltzmann, FiniteSpin.expectation,
    FiniteSpin.numerator, FiniteSpin.monomial_add, monomial_one, FiniteSpin.monomial_zero, mul_one]

/-- The signed two-point function is dominated by the ferromagnet. -/
theorem abs_correlation_le {K J : V → V → ℝ} {g h : V → ℝ}
    (hKJ : ∀ i j, |K i j| ≤ J i j) (hgh : ∀ i, |g i| ≤ h i) (i j : V) :
    |correlation K g i j| ≤ correlation J h i j := by
  rw [correlation_eq_expectation, correlation_eq_expectation]
  apply FiniteSpin.abs_expectation_le_of_abs_coupling_le
  rintro (⟨x, y⟩ | x) _
  · exact hKJ x y
  · exact hgh x

theorem correlation_mono_coupling {K J : V → V → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hKJ : K ≤ J) (i j : V) :
    correlation K 0 i j ≤ correlation J 0 i j :=
  (le_abs_self _).trans (abs_correlation_le
    (fun x y => (abs_of_nonneg (hK x y)).le.trans (hKJ x y)) (fun _ => abs_zero.le) i j)

theorem correlation_nonneg {J : V → V → ℝ} (hJ : ∀ i j, 0 ≤ J i j) (i j : V) :
    0 ≤ correlation J 0 i j :=
  (abs_nonneg (correlation J 0 i j)).trans (abs_correlation_le
    (fun x y => (abs_of_nonneg (hJ x y)).le) (fun _ => abs_zero.le) i j)

/-- Compare the pressure increments in a common nonnegative direction
by comparing magnetizations on the open segment. -/
private theorem P_increment_le {K J : V → V → ℝ} {g h a : V → ℝ} (ha : 0 ≤ a)
    (hmean : ∀ t : ℝ, 0 < t → t < 1 → ∀ i,
      mean K (g + t • a) i ≤ mean J (h + t • a) i) :
    P K (g + a) - P K g ≤ P J (h + a) - P J h := by
  let F (t : ℝ) := P J (h + t • a) - P K (g + t • a)
  let D (t : ℝ) :=
    (∑ i, a i * mean J (h + t • a) i) - ∑ i, a i * mean K (g + t • a) i
  have hd (t : ℝ) : HasDerivAt F (D t) t :=
    (hasDerivAt_P J h a t).fun_sub (hasDerivAt_P K g a t)
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t, ht, hs⟩ :=
    exists_hasDerivAt_eq_slope F D zero_lt_one hc.continuousOn (fun x _ => hd x)
  have hn : 0 ≤ D t :=
    sub_nonneg.mpr (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hmean t ht.1 ht.2 i) (ha i))
  rw [hs] at hn
  simp only [F, one_smul, zero_smul, add_zero, sub_zero, div_one] at hn
  linarith only [hn]

/-- The gain from a nonnegative field is increasing in every coupling. -/
theorem P_mono_coupling {K J : V → V → ℝ} {h : V → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hKJ : K ≤ J) (hh : 0 ≤ h) :
    P K h ≤ P J h := by
  have he := P_increment_le (K := K) (J := J) (g := 0) (h := 0) hh
    (fun t ht _ i => mean_mono_coupling hK hKJ (by
      rw [zero_add]
      exact fun j => mul_nonneg ht.le (hh j)) i)
  simpa only [zero_add, P_zero, sub_zero] using he

/-- The gains from two nonnegative fields are superadditive. -/
theorem P_add_le {J : V → V → ℝ} (hJ : ∀ i j, 0 ≤ J i j)
    {u v : V → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    P J u + P J v ≤ P J (u + v) := by
  have he := P_increment_le (K := J) (J := J) (g := 0) (h := u) hv
    (fun t _ _ i => mean_mono J hJ _ _ (add_le_add_left hu _) i)
  rw [zero_add, P_zero, sub_zero] at he
  exact le_sub_iff_add_le'.mp he

variable {W : Type*} [Fintype W]

/-- A sum on the larger graph with zero-extended coefficients is exactly
the sum of the pulled-back observable on the smaller graph. -/
private theorem sum_extend_mul (e : V ↪ W) (f : V → ℝ) (g : W → ℝ) :
    ∑ x, Function.extend e f 0 x * g x = ∑ i, f i * g (e i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) ?_, Finset.sum_map]
  · simp only [e.injective.extend_apply]
  · intro x _ hx
    have hn : ¬ ∃ i, e i = x := by simpa [Finset.mem_map] using hx
    rw [Function.extend_apply' _ _ _ hn, Pi.zero_apply, zero_mul]

omit [Fintype V] [Fintype W] in
private theorem abs_extend_le (e : V ↪ W) {f : V → ℝ} {g : W → ℝ}
    (hg : 0 ≤ g) (hfg : ∀ i, |f i| ≤ g (e i)) (x : W) :
    |Function.extend e f 0 x| ≤ g x := by
  by_cases hx : ∃ i, e i = x
  · obtain ⟨i, rfl⟩ := hx
    rw [e.injective.extend_apply]
    exact hfg i
  · rw [Function.extend_apply' _ _ _ hx, Pi.zero_apply, abs_zero]
    exact hg x

omit [Fintype V] [Fintype W] in
private def embedCoupling (e : V ↪ W) (K : V → V → ℝ) (x y : W) : ℝ :=
  Function.extend (e.prodMap e) (Function.uncurry K) 0 (x, y)

private theorem mass_embed (e : V ↪ W) (K : V → V → ℝ) (g : V → ℝ) (σ : W → Bool) :
    mass (embedCoupling e K) (Function.extend e g 0) σ = mass K g (σ ∘ e) := by
  unfold mass hamiltonian
  rw [sum_extend_mul]
  have h := sum_extend_mul (e.prodMap e) (Function.uncurry K)
    (fun z => sgn (σ z.1) * sgn (σ z.2))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [mul_assoc]
  exact congrArg Real.exp (congrArg (fun z => z + ∑ i, g i * sgn (σ (e i))) h)

/-- Adjoining isolated zero-field sites leaves every old observable unchanged.
The extra spin assignments cancel from numerator and denominator. -/
private theorem average_embed (e : V ↪ W) (K : V → V → ℝ) (g : V → ℝ)
    (f : (V → Bool) → ℝ) :
    average (embedCoupling e K) (Function.extend e g 0) (fun σ => f (σ ∘ e)) =
      average K g f := by
  obtain ⟨c, hc, h⟩ := sum_pullbackSpinConfig e
  simp only [average, part, mass_embed]
  rw [h (fun σ => mass K g σ * f σ), h (mass K g), mul_div_mul_left _ _ hc.ne']

/-- Magnetization increases when a finite ferromagnet is embedded in a
larger graph with at least the original couplings and nonnegative field. -/
theorem mean_le_of_embedding (e : V ↪ W) {K : V → V → ℝ} {J : W → W → ℝ}
    {g : V → ℝ} {h : W → ℝ} (hK : ∀ i j, 0 ≤ K i j) (hJ : ∀ i j, 0 ≤ J i j)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hKJ : ∀ i j, K i j ≤ J (e i) (e j))
    (hgh : ∀ i, g i ≤ h (e i)) (i : V) : mean K g i ≤ mean J h (e i) := by
  have hm : mean (embedCoupling e K) (Function.extend e g 0) (e i) = mean K g i :=
    average_embed e K g (fun σ => sgn (σ i))
  rw [← hm]
  refine (le_abs_self _).trans (abs_mean_le (fun x y => ?_) (fun x => ?_) (e i))
  · exact abs_extend_le (e.prodMap e) (f := Function.uncurry K) (g := Function.uncurry J)
      (fun z => hJ z.1 z.2) (fun z =>
        (abs_of_nonneg (hK z.1 z.2)).le.trans (hKJ z.1 z.2)) (x, y)
  · exact abs_extend_le e (f := g) hh (fun j => (abs_of_nonneg (hg j)).le.trans (hgh j)) x

/-- The zero-field pair remains dominated when the larger model has
additional vertices and arbitrary extra ferromagnetic bonds. -/
theorem correlation_le_of_embedding (e : V ↪ W) {K : V → V → ℝ} {J : W → W → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hJ : ∀ i j, 0 ≤ J i j)
    (hKJ : ∀ i j, K i j ≤ J (e i) (e j)) (i j : V) :
    correlation K 0 i j ≤ correlation J 0 (e i) (e j) := by
  have hpair : correlation (embedCoupling e K) (Function.extend e 0 0) (e i) (e j) =
      correlation K 0 i j :=
    average_embed e K 0 (fun σ => sgn (σ i) * sgn (σ j))
  rw [← hpair]
  refine (le_abs_self _).trans (abs_correlation_le (fun x y => ?_) (fun x => ?_) (e i) (e j))
  · exact abs_extend_le (e.prodMap e) (f := Function.uncurry K) (g := Function.uncurry J)
      (fun z => hJ z.1 z.2) (fun z =>
        (abs_of_nonneg (hK z.1 z.2)).le.trans (hKJ z.1 z.2)) (x, y)
  · exact abs_extend_le e (f := 0) (g := 0) le_rfl (fun _ => abs_zero.le) x

end IsingI.Barrier
end
