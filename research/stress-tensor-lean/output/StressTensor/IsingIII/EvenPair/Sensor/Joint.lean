module

public import StressTensor.IsingIII.EvenPair.Sensor.Report

/-! A joint function of two complete spin records can be replaced by
one bounded test of two local magnetic signals. The remote observable
and the other report are both included in each exterior comparison. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Sensor

open MeasureTheory Filter Metric UniqueCFT UniqueCFT.Entropy
open UniqueCFT.Transfer UniqueCFT.Entropy.Transfer UniqueCFT.Mixing
open UniqueCFT.Coupling (localField localField_le law limit_law)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology RealInnerProductSpace

open UniqueCFT.Entropy.Kosaki

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

private theorem two_labels (A : Bool → Finset Site) {F : SpinConfiguration → ℝ}
    (hl : SpinLocal (A true ∪ A false) F) (hf : ∀ τ, |F τ| ≤ 1) :
    ∃ f : Label (fun i => Pattern (A i)) → ℝ, (∀ l, |f l| ≤ 1) ∧
      ∀ τ, f (fun i => readPattern (A i) τ) = F τ := by
  let join (l : Label (fun i => Pattern (A i))) (x : Site) :=
    if hx : x ∈ A true then l true ⟨x, hx⟩ else
      if hx : x ∈ A false then l false ⟨x, hx⟩ else false
  refine ⟨fun l => F (join l), fun _ => hf _, fun τ => hl _ _ ?_⟩
  intro i hi
  dsimp only [join]
  split
  · rfl
  next hn =>
    rw [dite_eq_left ((Finset.mem_union.mp hi).resolve_left hn)]
    rfl

variable {V : Set Sharp.Position} {Z : Realization ν p a μ}
    {A : Bool → ℕ → Finset Site} {o : Bool → ℕ → Site} {R : ℕ → ℕ}
    {δ ε C : ℝ} {T : ℕ → Finset Site} {F G : ℕ → SpinConfiguration → ℝ}

/-- Both local screens can be used with a single arbitrary function of
the union of their two input patterns. -/
theorem joint_witness (L : ∀ i, InteriorReport Z V (A i) (o i) R δ) (hC : 0 < C)
    (hcut : ∀ᶠ n in atTop, ∀ i : Bool,
      Transfer.Separates ν.val ((L i).I n) (Transfer.shell (o i n) (R n)) (T n ∪ (L (!i)).I n) ∧
      CrossRatioBound (pair ν.val (Transfer.shell (o i n) (R n)) (T n ∪ (L (!i)).I n)) C)
    (lf : ∀ n, SpinLocal (A true n ∪ A false n) (F n))
    (lg : ∀ n, SpinLocal (T n) (G n))
    (hf : ∀ n τ, |F n τ| ≤ 1) (hg : ∀ n τ, |G n τ| ≤ 1)
    {u : ℕ → Lp ℝ 2 (law μ)} (hu : ∀ n, u n =ᵐ[law μ] fun ω => G n (Z.spin n ω))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ b ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure, ‖b‖ ≤ 1 ∧
      |(∫ τ, F n τ * G n τ ∂ν.val.toMeasure) - ⟪bulkMap μ b, u n⟫| ≤
        2 * (C * δ) + ε := by
  let I (n : ℕ) (i : Bool) := (L i).I n
  let H (n : ℕ) (i : Bool) := Transfer.shell (o i n) (R n)
  let O (n : ℕ) (i : Bool) := T n ∪ I n (!i)
  let E (i : Bool) := EuclideanSpace ℝ (L i).κ
  let B (n : ℕ) (i : Bool) := Pattern (A i n)
  let S (n : ℕ) (τ : SpinConfiguration) (i : Bool) := (L i).S n τ
  let y (ω : Coupling.Space) (i : Bool) := (L i).X ω
  let b (n : ℕ) (τ : SpinConfiguration) (i : Bool) := readPattern (A i n) τ
  let W : ∀ n, Rule (B n) E := fun n i =>
    spinAverage ν (I n i ∪ H n i) ((L i).S n) (readPattern (A i n))
  have hq : ∀ᶠ n in atTop, ∀ i, Screen ν (I n i) (H n i) (O n i)
      (W n i) (fun τ => b n τ i) (fun τ => S n τ i) C δ := by
    filter_upwards [hcut, eventually_all.mpr fun i => (L i).reports] with n hn hr
    intro i
    exact (hr i).2.screen ((L i).capture n) Finset.subset_union_left Finset.subset_union_right
      ((L i).read n) (hn i).1 hC (hn i).2
  have ho : ∀ᶠ n in atTop, ∀ i j, j ≠ i → I n j ⊆ O n i := by
    refine .of_forall fun n i j hj => ?_
    have heq : j = !i := by cases i <;> cases j <;> first | rfl | exact (hj rfl).elim
    rw [heq]
    exact Finset.subset_union_right
  have ht : ∀ᶠ n in atTop, ∀ i, T n ⊆ O n i :=
    .of_forall fun _ _ => Finset.subset_union_left
  have ms (n : ℕ) : Measurable (S n) := Measurable.of_eval fun i => ((L i).read n).measurable
  have my : Measurable[(localField V).comap Prod.fst] y := by
    let _ : MeasurableSpace Coupling.Space := (localField V).comap Prod.fst
    exact Measurable.of_eval fun i => (L i).measurable
  have hm := (limit_law μ).measurable.mono le_rfl (localField_le V)
  have hy : ∀ᵐ ω ∂law μ, ∀ i, Tendsto (fun n => S n (Z.spin n ω) i) atTop (𝓝 (y ω i)) :=
    ae_all_iff.mpr fun i => (L i).converges
  choose f hb hf' using fun n => two_labels (fun i => A i n) (lf n) (hf n)
  filter_upwards [family_witness Z.measure W f hb b ms (my.mono hm.comap_le le_rfl)
    hy lg hg hq ho ht he] with n hn
  obtain ⟨g, hg', hg'', hp⟩ := hn
  obtain ⟨v, hv, hv', heq⟩ := bounded_lpMeas_pullback (limit_law μ) (localField_le V)
    zero_le_one (hg'.measurable.comp my) (fun _ => hg'' _)
  have hi : ⟪bulkMap μ v, u n⟫ = ∫ ω, G n (Z.spin n ω) * g (y ω) ∂law μ := by
    rw [real_inner_comm, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu n, heq] with ω h₁ h₂
    rw [h₁, h₂, Real.inner_apply]
    rfl
  refine ⟨v, hv, hv', ?_⟩
  rw [hi]
  have eq (τ : SpinConfiguration) : f n (b n τ) = F n τ := hf' n τ
  simpa only [eq, Fintype.card_bool, Nat.cast_ofNat, mul_comm (G n _) (F n _)] using hp

end StressTensor.IsingIII.EvenPair.Sensor
end
