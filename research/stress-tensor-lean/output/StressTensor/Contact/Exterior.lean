module

public import StressTensor.Contact.Row
public import StressTensor.Contact.Test
public import StressTensor.Agreement.Outer
public import StressTensor.Magnetic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! For each positive physical cutoff the single-stress lattice table
is uniformly bounded in L² on the full configuration space. Thus its
integral converges even when the magnetic supports overlap arbitrarily.
Only the norm of a cubical prediction and the stated point limits enter. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Agreement
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ} {K : MixedKernel}
    {a ρ D M L : ℝ} {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}

private def node (S : Finset Site) (m : ℕ) (p : ↥S × (Fin m → ↥S)) : Node m :=
  (p.1.val, Subtype.val ∘ p.2)

private theorem node_injective (S : Finset Site) (m : ℕ) : Function.Injective (node S m) := by
  intro p q h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (funext fun i => Subtype.ext (congrFun (congrArg Prod.snd h) i))

theorem exact_cut_square (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (ρ : ℝ) (ha : 0 < a) (hw : TestBound H f L M) :
    Integrable (fun p => cutStep ν z ℓ H f ρ a p ^ 2) volume ∧
    (∫ p, cutStep ν z ℓ H f ρ a p ^ 2) =
      ∑ o : ↥(physicalBox L a), a^3 *
        ∑ q : Fin m → ↥(physicalBox L a), (a^3)^m *
          cutTable ν z ℓ H f ρ a (o.val, Subtype.val ∘ q)^2 := by
  classical
  let S := physicalBox L a
  let T := Finset.univ.image (node S m)
  have hz (p : Node m) (hp : p ∉ T) : table ν z ℓ H f a p = 0 := by
    apply table_zero
    by_cases h : p.1 ∈ S
    · by_cases hq : ∀ i, p.2 i ∈ S
      · exact (hp (Finset.mem_image.mpr
          ⟨(⟨p.1,h⟩, fun i => ⟨p.2 i,hq i⟩), Finset.mem_univ _, rfl⟩)).elim
      obtain ⟨i,hi⟩ := not_forall.mp hq
      exact Or.inr ⟨i,hw.magnetic_off ha i _ hi⟩
    exact Or.inl (hw.tensor_off ha _ h)
  have ht (p : Node m) (hp : p ∉ T) : cutTable ν z ℓ H f ρ a p ^ 2 = 0 := by
    simp [cutTable,hz p hp]
  obtain ⟨hi,he⟩ := integral_select ha (fun p => cutTable ν z ℓ H f ρ a p ^ 2) T ht
  simp only [cutStep_eq_cutTable]
  refine ⟨hi,he.trans ?_⟩
  rw [Finset.sum_image (node_injective S m).injOn, Fintype.sum_prod_type]
  simp only [node, Finset.mul_sum, mul_assoc]
  rfl

theorem window_physical (ν : CriticalState) (hL : 1 ≤ L) :
    ∃ D > 0, ∀ (a : ℝ), 0 < a → a ≤ 1 →
      Window ν D a (Subtype.val : ↥(physicalBox L a) → Site) := by
  have hp := zero_lt_one.trans_le hL
  obtain ⟨D,hd,h⟩ := window_exists ν (R := 2 * L) (by positivity)
  refine ⟨D,hd,fun a ha ha' => h ha ha' _ Subtype.val_injective ?_⟩
  intro i j
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans ((add_le_add
    (norm_physicalBox ha hp.le j.property) (norm_physicalBox ha hp.le i.property)).trans_eq
      (two_mul _).symm)

theorem magnetic_bound (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), (z a : ℝ)^2 * axialCorrelation ν ⌊1/a⌋₊ ≤ 2 := by
  have hq := axial_limit h.1.1 h.2.1.nonzero
    (Δ := Δ) h.2.2.1 zero_lt_one (v := fun _ => 1) tendsto_const_nhds
  rw [Real.one_rpow] at hq
  exact hq.eventually_le_const one_lt_two

theorem exterior_l2 (h : IsMagneticCFTLimit ν z μ R Δ) (hb : PredictionBound ν ℓ)
    (hH : IsTensorTest H) (hf : IsCompactFamily f) (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), Integrable (fun p => cutStep ν z ℓ H f ρ a p ^ 2) volume ∧
      (∫ p, cutStep ν z ℓ H f ρ a p ^ 2) ≤ C := by
  obtain ⟨L,M,hw⟩ := test_bound hH hf
  obtain ⟨D,hd,hD⟩ := window_physical ν hw.radius
  obtain ⟨C,hc,hp⟩ := hb.physical hρ (zero_le_one.trans hw.constant)
  let B := C * (M^m)^2 * wickCost m * (D * 2)^m
  have hB : 0 ≤ B := by have := wickCost_nonneg m; unfold B; positivity
  refine ⟨D * B,?_⟩
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin, ht.eventually_le_const zero_lt_one, magnetic_bound h]
    with a ha ha' hz
  change 0 < a at ha
  obtain ⟨hi,he⟩ := exact_cut_square ν z ℓ ρ ha hw
  refine ⟨hi,he.trans_le ?_⟩
  have hd' := hD a ha ha'
  refine (Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left
    (row_estimate hd' z hw.magnetic o.val (hp a ha _ (hw.tensor _)) hz) (by positivity))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change _ * (a^3 * B) ≤ _
  exact (mul_le_mul_of_nonneg_right hd'.card (by positivity : 0 ≤ a^3 * B)).trans_eq
    (by field_simp)

/-- The exterior limit is the integral of the *same* separated kernel.
No extra moment assumption on overlapping magnetic windows occurs here. -/
theorem exterior_limit (h : IsMagneticCFTLimit ν z μ R Δ) (hb : PredictionBound ν ℓ)
    (hK : HasSeparatedLimit ν z ℓ K) (hH : IsTensorTest H)
    (hf : IsCompactFamily f) (hρ : 0 < ρ) :
    IntegrableOn (integrand K H f) (outside ρ) volume ∧
    Tendsto (fun a => ∫ p, cutStep ν z ℓ H f ρ a p) (𝓝[>] 0)
      (𝓝 (∫ p in outside ρ, integrand K H f p)) :=
  outer_limit hK hH hf ρ (exterior_l2 h hb hH hf hρ)

end StressTensor.Contact
end
