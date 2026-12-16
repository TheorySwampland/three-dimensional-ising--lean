module

public import UniqueCFT.Conformal.Probe.Tensor
public import UniqueCFT.Conformal.Probe.Bound
public import UniqueCFT.Observation.Entropy.Tensor
import Mathlib.Tactic.Positivity

/-! Physical integral tests yield the per-order hypothesis in the
conditional density estimate. The microscopic index controls both
the spin space and the observation space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Filter Observation Observation.Mixture

/-- A term of the moment series realized by a spatial kernel. -/
structure Coefficient {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Y → ℝ) (a : ℝ) : Prop where
  mem : MemLp f 2 μ
  eq : a = ∫ y, f y ^ 2 ∂μ

section Realization

variable {X Ω Ω' E I B : Type*} [MeasurableSpace X] [MeasurableSpace B]
  [Fintype Ω] [Fintype Ω'] [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass Ω']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
  {μ : Measure X} [SigmaFinite μ] {ρ : Measure B} [IsProbabilityMeasure ρ]
  {S : Ω → E} {T : Ω' → E} {ξ : Ω → X → ℝ} {η : Ω' → X → ℝ}
  {p : B → Ω → ℝ} {q : B → Ω' → ℝ}

/-- Gram entries of the spatial signals suffice to realize every
conditional tensor, independently of the chosen observation basis. -/
theorem Coefficient.of_pairing (hS : Pairing μ S S ξ ξ) (hST : Pairing μ S T ξ η)
    (hT : Pairing μ T T η η) (b : OrthonormalBasis I ℝ E)
    (mp : ∀ i, Measurable fun y => p y i) (hp : ∀ y i, 0 ≤ p y i)
    (hp1 : ∀ y, ∑ i, p y i = 1) (mξ : ∀ i, Measurable (ξ i))
    (mq : ∀ j, Measurable fun y => q y j) (hq : ∀ y j, 0 ≤ q y j)
    (hq1 : ∀ y, ∑ j, q y j = 1) (mη : ∀ j, Measurable (η j)) (n : ℕ) :
    Coefficient (ρ.prod (Measure.pi (fun _ => μ))) (difference p q ξ η n)
      (conditionalMomentDistanceSq ρ p q S T b n) := by
  have hm : MemLp (difference p q ξ η n) 2 (ρ.prod (Measure.pi (fun _ => μ))) :=
    (hS.memLp mp hp hp1 mξ n).sub (hT.memLp mq hq hq1 mη n)
  exact ⟨hm, conditionalMomentDistanceSq_eq hS hST hT b n hm.integrable_sq⟩

end Realization

section Limit

variable {ι : Type*} {l : Filter ι} {A r D K θ : ℝ}

theorem eventually_coefficient_le {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)]
    {κ : ∀ i, Measure (Z i)} [∀ i, IsFiniteMeasure (κ i)]
    {W : Type*} [MeasurableSpace W] {f : ∀ i, Z i → ℝ} {a : ι → ℝ}
    {M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hm : ∀ᶠ i in l, (κ i).real Set.univ ≤ M)
    (he : ∀ᶠ i in l, Coefficient (κ i) (f i) (a i))
    (htest : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∃ ν : Measure W,
      IsProbabilityMeasure ν ∧ Tested (κ i) ν (f i) A δ)
    (c : ℝ) (hc : A < c) : ∀ᶠ i in l, a i ≤ c := by
  filter_upwards [he, eventually_sq_le_of_tests hA hM hm
    (he.mono fun _ hi => hi.mem) htest c hc] with i hi h
  exact hi.eq.trans_le h

/-- Uniformity is needed for the coarse series envelope alone. The
position test, its mass bound and all cutoffs may depend on the order. -/
theorem density_bound {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {Γ : ∀ i, Measure (Y i)} {u v : ∀ i, Y i → ℝ} {a : ι → ℕ → ℝ}
    {Z : ℕ → ι → Type*} [∀ n i, MeasurableSpace (Z n i)]
    {κ : ∀ n i, Measure (Z n i)} [∀ n i, IsFiniteMeasure (κ n i)]
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
    {f : ∀ n i, Z n i → ℝ}
    (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1) (hD : 0 ≤ D)
    (hs : A / (1 - r) ≤ D ^ 2)
    (henv : ∀ᶠ i in l, TensorEstimate (Γ i) (u i) (v i) (a i) K θ)
    (hm : ∀ n, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, (κ n i).real Set.univ ≤ M)
    (he : ∀ n, ∀ᶠ i in l, Coefficient (κ n i) (f n i) (a i n))
    (htest : ∀ n, ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∃ ν : Measure (W n),
      IsProbabilityMeasure ν ∧
        Tested (κ n i) ν (f n i) (A * r ^ n * n.factorial) δ) :
    LimL2Bound l Γ (fun i x => v i x - u i x) D := by
  apply LimL2Bound.of_tensor_estimates hK hθ hθ' hA hr hr' hD hs henv
  intro n
  obtain ⟨M, hM, hmn⟩ := hm n
  exact eventually_coefficient_le (by positivity) hM hmn (he n) (htest n)

end Limit

end UniqueCFT.Probe
end
