module

public import StressTensor.Contact.Gram
public import UniqueCFT.Lattice.Mixing.GermMoment
import UniqueCFT.Observation.CellCovariance
import Mathlib.Tactic.Ring

/-! Finite even moments of local readings with explicit homogeneous scales.
Two successive applications of Cauchy--Schwarz suffice for the two nearest
legs and the complementary product, independently of magnetic arity. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory UniqueCFT.Mixing QFTModel.Ising3D

abbrev Observable := SpinConfiguration → ℝ

/-- A homogeneous upper bound on the L^(2k) norm. -/
structure Level (ν : CriticalState) (F : Observable) (k : ℕ) (d : ℝ) : Prop where
  support : ∃ S : Finset Site, SpinLocal S F
  nonneg : 0 ≤ d
  power : (∫ σ, (F σ ^ k)^2 ∂ν.val.toMeasure) ≤ (d ^ k)^2

variable {ν : CriticalState} {F G : Observable} {u v : ℝ} {k : ℕ}

theorem Level.mono (hf : Level ν F k u) (h : u ≤ v) : Level ν F k v :=
  ⟨hf.support,hf.nonneg.trans h,hf.power.trans
    (pow_le_pow_left₀ (pow_nonneg hf.nonneg _) (pow_le_pow_left₀ hf.nonneg h _) _)⟩

theorem Level.mem (hf : Level ν F k u) (n : ℕ) :
    MemLp (fun σ => F σ^n) 2 ν.val.toMeasure := by
  obtain ⟨S,hS⟩ := hf.support
  have hl : SpinLocal S (fun σ => F σ ^ n) := fun σ τ h => congrArg (· ^ n) (hS _ _ h)
  exact hl.memLp_two ν.val

theorem Level.mem_two (hf : Level ν F k u) : MemLp F 2 ν.val.toMeasure := by
  obtain ⟨_, hs⟩ := hf.support
  exact hs.memLp_two _

theorem Level.mul (hf : Level ν F (2*k) u) (hg : Level ν G (2*k) v) :
    Level ν (fun σ => F σ * G σ) k (u * v) := by
  obtain ⟨S,hS⟩ := hf.support
  obtain ⟨T,hT⟩ := hg.support
  refine ⟨⟨_,hS.product hT⟩,mul_nonneg hf.nonneg hg.nonneg,?_⟩
  apply le_of_sq_le_sq _ (sq_nonneg _)
  have h := (cauchy_sq (hf.mem (2*k)) (hg.mem (2*k))).trans
    (mul_le_mul hf.power hg.power (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm k 2] using h

theorem Level.square (hf : Level ν F 1 u) : (∫ σ, F σ^2 ∂ν.val.toMeasure) ≤ u^2 := by
  simpa only [pow_one] using hf.power

theorem Level.root (hf : Level ν F 1 u) : Real.sqrt (∫ σ, F σ^2 ∂ν.val.toMeasure) ≤ u :=
  Real.sqrt_le_iff.mpr ⟨hf.nonneg,hf.square⟩

theorem Level.mass (hf : Level ν F 1 u) : (∫ σ, |F σ| ∂ν.val.toMeasure) ≤ u :=
  UniqueCFT.Observation.integral_abs_le_of_sq hf.mem_two hf.nonneg hf.square

theorem Level.abs_mul (hf : Level ν F 1 u) (hg : Level ν G 1 v) :
    (∫ σ, |F σ * G σ| ∂ν.val.toMeasure) ≤ u * v :=
  (cauchy_abs hf.mem_two hg.mem_two).trans
    (mul_le_mul hf.root hg.root (Real.sqrt_nonneg _) hf.nonneg)

theorem Level.pair (hf : Level ν F 1 u) (hg : Level ν G 1 v) :
    |∫ σ, F σ * G σ ∂ν.val.toMeasure| ≤ u * v :=
  abs_integral_le_integral_abs.trans (hf.abs_mul hg)

theorem Level.mul_two (hf : Level ν F 2 u) (hg : Level ν G 2 v) :
    Level ν (fun σ => F σ * G σ) 1 (u*v) :=
  Level.mul (k := 1) hf hg

theorem Level.mul_four (hf : Level ν F 4 u) (hg : Level ν G 4 v) :
    Level ν (fun σ => F σ * G σ) 2 (u*v) :=
  Level.mul (k := 2) hf hg

variable {m : ℕ}

/-- Every subproduct is bounded by a common moment, even if some or all
of the factors are the same reading. -/
private theorem product_bound (s : Finset (Fin m)) (f : Fin m → ℝ) (k : ℕ) :
    ((∏ i ∈ s, f i)^k)^2 ≤ 1 + ∑ i, (f i ^ (k*(m+1)))^2 := by
  have hn : 0 ≤ ∑ i, (f i ^ (k*(m+1)))^2 := by positivity
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp only [hs, Finset.prod_empty, one_pow]
    exact le_add_of_nonneg_right hn
  obtain ⟨j,_,hj⟩ := s.exists_max_image (fun i => (f i ^ k)^2) hs
  have hc : s.card ≤ m+1 := (Finset.card_le_univ _).trans (by simp)
  have he : (f j ^ (k*(m+1)))^2 = ((f j ^ k)^2)^(m+1) := by
    rw [pow_mul, ← pow_mul (f j ^ k), Nat.mul_comm (m+1), pow_mul (f j ^ k)]
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  refine (Finset.prod_le_prod₀ (fun i _ => sq_nonneg ((f i)^k)) (fun i hi =>
    (hj i hi).trans (le_max_right (1:ℝ) _))).trans ?_
  rw [Finset.prod_const]
  refine (pow_le_pow_right₀ (le_max_left ..) hc).trans ?_
  rw [max_pow_of_nonneg zero_le_one (sq_nonneg _), one_pow, ← he]
  exact max_le (le_add_of_nonneg_right hn)
    ((Finset.single_le_sum (f := fun i => (f i ^ (k*(m+1)))^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one))

theorem local_product {ι : Type*} {S : Finset Site} {G : ι → Observable} {s : Finset ι}
    (hg : ∀ i ∈ s, SpinLocal S (G i)) : SpinLocal S (fun σ => ∏ i ∈ s, G i σ) :=
  fun σ τ h => Finset.prod_congr rfl fun i hi => hg i hi σ τ h

theorem finite_product {ι : Type*} {G : ι → Observable} {s : Finset ι}
    (hg : ∀ i, ∃ S, SpinLocal S (G i)) : ∃ S, SpinLocal S (fun σ => ∏ i ∈ s, G i σ) := by
  choose S hS using hg
  exact ⟨s.biUnion S,local_product fun i hi =>
    (hS i).mono (fun _ hj => Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)⟩

theorem subproduct (s : Finset (Fin m)) (hk : 0 < k) {G : Fin m → Observable}
    (hg : ∀ i, Level ν (G i) (k*(m+1)) u) :
    Level ν (fun σ => ∏ i ∈ s, G i σ) k (1 + m * (u ^ (k*(m+1)))^2) := by
  let H (i : Fin m) (σ : SpinConfiguration) := (G i σ ^ (k*(m+1))) ^ 2
  have hi (i : Fin m) : Integrable (H i) ν.val.toMeasure :=
    ((hg i).mem _).integrable_sq
  have hj := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hs : 0 ≤ (m:ℝ) * (u ^ (k*(m+1)))^2 := by positivity
  refine ⟨finite_product (fun i => (hg i).support), by positivity, ?_⟩
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((integrable_const (1 : ℝ)).add hj) (Eventually.of_forall fun σ =>
      product_bound s (fun i => G i σ) k)).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hj, integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ (fun i _ => hi i)]
  have hu : (∑ i, ∫ σ, H i σ ∂ν.val.toMeasure) ≤ ∑ _i : Fin m, (u ^ (k*(m+1))) ^ 2 :=
    Finset.sum_le_sum fun i _ => (hg i).power
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  refine (add_le_add_right hu 1).trans ?_
  rw [← pow_mul _ k 2]
  exact le_self_pow₀ (le_add_of_nonneg_right hs) (Nat.mul_ne_zero hk.ne' (by decide : (2:ℕ) ≠ 0))

end StressTensor.Contact
end
