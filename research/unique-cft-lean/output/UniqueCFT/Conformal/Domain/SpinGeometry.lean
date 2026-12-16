module

public import UniqueCFT.Conformal.Domain.SpinProduct
public import UniqueCFT.Lattice.Observation.CellSupport
public import UniqueCFT.Lattice.Sharp.Support
public import UniqueCFT.Field.Coupling.Dense
public import UniqueCFT.Field.Coupling.Magnetic

/-! A separated local measurement in the limiting law can be tested
by a uniformly separated pair of finite spin records at every fine
mesh. The far region is not required to be bounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set QFTInfra.Foundation QFTModel.Ising3D Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology Classical

structure Gap (k : ℕ) (d : ℝ) (U V : Set (Point 2)) : Prop where
  positive : 0 < d
  diameter : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ (k : ℝ) * d
  separated : ∀ x ∈ U, ∀ y ∈ V, d ≤ dist y x

variable {k b : ℕ} {d a : ℝ} {U V : Set (Point 2)} {S T : Finset Site}

theorem Gap.lattice (h : Gap k d U V) (ha : 0 < a) (hs : 2*a ≤ d)
    (hS : ∀ i ∈ S, latticePoint a i ∈ U) (hT : ∀ i ∈ T, latticePoint a i ∈ V) :
    ∃ o : Site, (∀ i ∈ S, latticeRadius (i-o) ≤ (2*k) * ⌊d/a⌋₊) ∧
      ∀ i ∈ S, ∀ j ∈ T, ⌊d/a⌋₊ ≤ latticeRadius (j-i) := by
  have hd := h.positive
  have hh : d ≤ 2 * (a * (⌊d/a⌋₊ : ℝ)) := by
    have hh := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (d/a))
    linarith
  have hex : ∃ o : Site, ∀ i ∈ S, latticeRadius (i-o) ≤ (2*k) * ⌊d/a⌋₊ := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨o,ho⟩
    · exact ⟨0, by simp⟩
    refine ⟨o, fun i hi => ?_⟩
    rw [← Nat.cast_le (α := ℝ), ← mul_le_mul_iff_right₀ ha, ← Observation.site_distance ha]
    refine (h.diameter _ (hS _ hi) _ (hS _ ho)).trans ?_
    push_cast
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k)).trans_eq (by ring)
  obtain ⟨o,ho⟩ := hex
  refine ⟨o,ho,fun i hi j hj => ?_⟩
  rw [← Nat.cast_le (α := ℝ), ← mul_le_mul_iff_right₀ ha, ← Observation.site_distance ha]
  exact ((le_div_iff₀' ha).mp (Nat.floor_le (by positivity : 0 ≤ d/a))).trans
    (h.separated _ (hS _ hi) _ (hT _ hj))

theorem Gap.eventually {a : ℕ → ℝ} (h : Gap k d U V)
    (ha : QuantumFieldTheory.IsVanishingMesh a) (b : ℕ) :
    ∀ᶠ n in atTop, b ≤ ⌊d/a n⌋₊ ∧ 2*a n ≤ d := by
  have hd := h.positive
  have ht := ((ha.2.const_mul (b : ℝ)).eventually_le_const (show (b : ℝ) * 0 < d by simpa))
  have hs := ((ha.2.const_mul 2).eventually_le_const (show 2*0 < d by simpa))
  filter_upwards [ht,hs] with n hn hn'
  exact ⟨Nat.le_floor ((le_div_iff₀ (ha.1 n)).mpr hn),hn'⟩

def Sampled (ν : CriticalState) (p : NormalizationTest) (U : Set (Point 2))
    (F : TemperedField → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ S : Finset Site, (∀ i ∈ S, latticePoint a i ∈ U) ∧
    SpinLocal S (fun σ => F (normalizedMagnetization ν p a σ))

theorem cylinder_sampled (ν : CriticalState) (p : NormalizationTest)
    {μ : FieldLaw} {f : Lp ℝ 2 μ.toMeasure}
    (h : f ∈ Coupling.Cylinder.functions U μ.toMeasure) :
    ∃ (F : TemperedField → ℝ) (B : ℝ), Continuous F ∧ (∀ ω, |F ω| ≤ B) ∧
      f =ᵐ[μ.toMeasure] F ∧ Sampled ν p U F := by
  obtain ⟨ι, hi, v, G, B, hG, hb, hf⟩ := h
  let : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun ω => G (Coupling.Cylinder.read v ω), B,
    hG.comp (continuous_pi fun i => continuous_eval_const (v i).val),
    fun _ => hb _, hf, ?_⟩
  intro a ha
  choose S hS hlocal using fun i => Coupling.exists_spin_local ν p ha (v i).property.1
  refine ⟨Finset.univ.biUnion S, ?_, ?_⟩
  · intro j hj
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hj
    exact (v i).property.2 (hS i j hi)
  · intro σ τ he
    apply congrArg G
    funext i
    exact hlocal i σ τ (fun j hj => he _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩))

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
